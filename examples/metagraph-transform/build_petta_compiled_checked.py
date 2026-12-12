"""Use the Cesta checked registry at original compiled PeTTa ports."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess

from build_he_checked_visit import append_rows, before
from build_petta_application_observer import digest
from build_petta_compiled_origin_observer import (
    HERE, OPEN_PIN, SEARCH_PIN, insert, instrument_open, instrument_search,
)

ROUTE = "evaluator.petta-compiled-origin"
REGISTRY = ("lib/checked_routes.data", "src/checked_routes.export", "src/checked.h",
            "src/checked.c", "src/generated/checked_routes.generated.h")


def registry(src):
    src = append_rows(src, "(Row 2 FAULT_INJECTION",
        '      (Row 3 PETTA_SHAPE "unsupported-shape" "reference cannot observe this clause or native outcome")\n'
        '      (Row 4 PETTA_CHANGED "changed-read" "the owner changed during the reference scan")')
    src = append_rows(src, "(Row 4 MG_ACCEPTANCE",
        '      (Row 5 PETTA_COMPILED_ORIGIN "petta-compiled-origin" sequence fresh identity '
        '"source occurrences in the captured owner, reached activations and one-shot loans; '
        'does not evaluate clause bodies")')
    src = append_rows(src, "(Row MG_ACCEPTANCE RESOURCE",
        "      (Row PETTA_COMPILED_ORIGIN RESOURCE)\n"
        "      (Row PETTA_COMPILED_ORIGIN PETTA_SHAPE)\n"
        "      (Row PETTA_COMPILED_ORIGIN PETTA_CHANGED)")
    src = append_rows(src, "MG_ACCEPTANCE fast reference true true true false error",
        f'      (Row 5 EVALUATOR_PETTA_COMPILED_ORIGIN "{ROUTE}" evaluator\n'
        '        "the original compiled PeTTa clause and host-delivery ports"\n'
        '        "raw occurrence scan and correspondence of the native issue and accept records"\n'
        '        "PeTTaOpenEquationOrigins and NativeCallAncestry; equal-copy and live-transfer controls"\n'
        '        PETTA_COMPILED_ORIGIN fast fast true false true true flag)')
    return append_rows(src, "(Row 15 KERNEL_MG_KNOWN",
        '      (Row 16 PETTA_COMPILED_SOURCES EVALUATOR_PETTA_COMPILED_ORIGIN "sources" '
        '"ordered compiled clauses of a named arity at compilation")\n'
        '      (Row 17 PETTA_COMPILED_ACTIVATION EVALUATOR_PETTA_COMPILED_ORIGIN "activation" '
        '"source of a reached activation; may have left the live space")\n'
        '      (Row 18 PETTA_COMPILED_LOAN EVALUATOR_PETTA_COMPILED_ORIGIN "loan" '
        '"an issued packet and the accepting host boundary; no completion claim after a cut")')


def checked_open(src):
    src = instrument_open(src)
    src = before(src, "/* Metadata from the catalogue while its declaration lease is live. */",
                 '#include "petta-compiled-checked-sources.inc"\n')
    src = insert(src, "    SymbolId head;\n} OemPortSource;",
                 "    SymbolId head;\n    PeCheckedSource checked;\n} OemPortSource;")
    src = insert(src, "static OemPortSource oem_port_source(SymbolId head, const PettaEquationCandidate *c) {",
                 """static OemPortSource oem_port_source(SymbolId head, const PettaEquationCandidate *c,
                                         Space *space, bool sampled) {
    PeCheckedSource checked = sampled ? pe_checked_source(space, head, c)
                                     : (PeCheckedSource){0};""")
    src = insert(src, '    if (!name || (strcmp(name, "open-resume") && strcmp(name, "late-bound")))',
                 '    if (!name || (!cetta_check_period(PE_CHECK_ROUTE) &&\n'
                 '        (!pe_checked_trace || (strcmp(name, "open-resume") && strcmp(name, "late-bound")))))')
    src = insert(src, "    const SpaceEquationOccurrenceId *r = &c->occurrence;",
                 "    if (!pe_checked_trace)\n        return (OemPortSource){id, head, checked};\n"
                 "    const SpaceEquationOccurrenceId *r = &c->occurrence;")
    src = insert(src, "    return (OemPortSource){id, head};",
                 "    return (OemPortSource){id, head, checked};")
    src = before(src, "static bool oem_compile_relation(CettaOpenEquationProgram *program,",
                 '#include "petta-compiled-checked-word.inc"\n\n')
    src = before(src, "    SymbolId algebraic_nil = SYMBOL_ID_NONE;\n    SymbolId algebraic_cons = SYMBOL_ID_NONE;",
                 """    bool port_sampled = CETTA_CHECK_ACTIVE(PE_CHECK_ROUTE) &&
                        cetta_check_sample(PE_CHECK_ROUTE);
    SpaceReadToken port_before = port_sampled ? space_read_token(program->space) : (SpaceReadToken){0};
""")
    src = insert(src, "                oem_port_source(head, &candidates[index]);",
                 "                oem_port_source(head, &candidates[index], program->space, port_sampled);")
    src = before(src, "    program->compiling_trusted = false;\n    free(candidates);",
                 """    if (port_sampled && ok && program->equation_len > first)
        pe_checked_word(program->space, head, arity, program->equations + first,
                        program->equation_len - first, port_before);
""")
    src = insert(src, "    uint64_t port_id, port_branch, port_answer, port_loan, port_loan_branch;",
                 "    uint64_t port_id, port_branch, port_answer, port_loan, port_loan_branch, port_audit;")
    src = before(src, "static void oem_port_activate(", '#include "petta-compiled-checked-loans.inc"\n\n')
    src = before(src, "    SpaceReadToken live = space_read_token(space);\n    fprintf(stderr, ",
                 """    if (s->checked.word != PE_ABSENT) {
        SpaceReadToken at_use = space_read_token(space);
        PeCheckStatus verdict = s->checked.word;
        if (verdict == PE_EXACT && (at_use.instance_id != s->checked.instance ||
                                   at_use.revision < s->checked.revision))
            verdict = PE_WRONG;
        pe_checked_count(CETTA_CHECK_POINT_PETTA_COMPILED_ACTIVATION, verdict);
    }
    if (!pe_checked_trace)
        return;
""")
    src = insert(src, "    if (eq->port_source.id)\n        port_cell = oem_port_cell(",
                 "    if (pe_checked_trace && eq->port_source.id)\n        port_cell = oem_port_cell(")
    src = insert(src, "    if (!cursor->port_branch)\n        return;",
                 "    if (!pe_checked_trace || !cursor->port_branch)\n        return;")
    src = insert(src, "    if (!branch)\n        return;\n    uint64_t remaining = 0u;",
                 "    if (!pe_checked_trace || !branch)\n        return;\n    uint64_t remaining = 0u;")
    src = insert(src, """    if (!branch)
        return;
    cursor->port_loan_branch = branch;
    cursor->port_loan = oem_port_ticket();""",
                 """    if (!branch) {
        if (step == CETTA_OPEN_EQUATION_ANSWER || step == CETTA_OPEN_EQUATION_HOST)
            (void)pe_checked_loan_issue(cursor, step, value);
        return;
    }
    cursor->port_loan_branch = branch;
    cursor->port_loan = oem_port_ticket();
    cursor->port_audit = pe_checked_loan_issue(cursor, step, value);
    if (!pe_checked_trace)
        return;""")
    src = insert(src, "    cursor->port_answer = cursor->port_loan = 0u;",
                 "    cursor->port_answer = cursor->port_loan = cursor->port_audit = 0u;")
    src = insert(src, "bool port_oem_read(const CettaOpenEquationCursor *cursor, uint64_t ids[3])",
                 "bool port_oem_read(const CettaOpenEquationCursor *cursor, uint64_t ids[4])")
    src = insert(src, "    ids[2] = cursor->port_loan;",
                 "    ids[2] = cursor->port_loan;\n    ids[3] = cursor->port_audit;")
    src = insert(src, "void port_oem_accept(const uint64_t ids[3], const char *mode) {",
                 """void port_oem_accept(const uint64_t ids[4], const char *mode, bool owned_top) {
    pe_checked_delivered(ids, mode, owned_top);
    if (!pe_checked_trace)
        return;""")
    return insert(src, """    uint64_t ids[3];
    if (port_oem_read(cursor, ids))
        port_oem_accept(ids, mode);""",
                  """    uint64_t ids[4];
    if (port_oem_read(cursor, ids))
        port_oem_accept(ids, mode, false);""")


def checked_search(src):
    src = instrument_search(src)
    src = before(src, "static uint64_t port_open_begin(const Atom *head, size_t count, Space *space) {",
                 "extern bool port_oem_trace_enabled(void);\n")
    src = insert(src, "static uint64_t port_open_begin(const Atom *head, size_t count, Space *space) {",
                 "static uint64_t port_open_begin(const Atom *head, size_t count, Space *space) {\n"
                 "    if (!port_oem_trace_enabled()) return 0u;")
    src = insert(src, "extern bool port_oem_read(const CettaOpenEquationCursor *, uint64_t [3]);",
                 "extern bool port_oem_read(const CettaOpenEquationCursor *, uint64_t [4]);")
    src = insert(src, "extern void port_oem_accept(const uint64_t [3], const char *);",
                 "extern void port_oem_accept(const uint64_t [4], const char *, bool);")
    src = insert(src, """    uint64_t port_host_ids[3];
    bool port_borrowed = port_oem_read(open->cursor, port_host_ids);""",
                 """    uint64_t port_host_ids[4];
    bool port_borrowed = port_oem_read(open->cursor, port_host_ids);
    bool port_owned_top = machine->choice_len == holder + 1u &&
        !machine->choices[holder].as.answers.open_borrowed;""")
    return insert(src, '        port_oem_accept(port_host_ids, terminal ? "transfer" : "host");',
                  '        port_oem_accept(port_host_ids, terminal ? "transfer" : "host", port_owned_top);')


def build_registry(provider, out, cesta, render=registry):
    for part in REGISTRY[1:-1]:
        shutil.copyfile(provider / part, out / part)
    table, header = out / REGISTRY[0], out / REGISTRY[4]
    original = (provider / REGISTRY[0]).read_text()
    table.write_text(original)
    export = [cesta, "export-header", "checked_routes.export", "-o", header]
    subprocess.run(export, cwd=out / "src", check=True)
    if digest(header) != digest(provider / REGISTRY[4]):
        raise ValueError("Cesta does not reproduce the provider registry")
    table.write_text(render(original))
    subprocess.run([cesta, "tables", "check", table], cwd=out, check=True, stdout=subprocess.DEVNULL)
    subprocess.run(export, cwd=out / "src", check=True)
    enum = r"^    (CETTA_CHECK_[A-Z0-9_]+) = ([0-9]+)"
    old = dict(re.findall(enum, (provider / REGISTRY[4]).read_text(), re.M))
    new = dict(re.findall(enum, header.read_text(), re.M))
    if any(new.get(key) != value for key, value in old.items() if not key.endswith("_COUNT")):
        raise ValueError("an old registry value changed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("provider", type=Path)
    p.add_argument("frozen", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    provider, frozen, out = a.provider.resolve(strict=True), a.frozen.resolve(strict=True), a.output.resolve()
    if out.exists() or any(out.is_relative_to(path) or path.is_relative_to(out)
                           for path in (provider, frozen)) or frozen.is_relative_to(provider):
        p.error("output, frozen input, and provider must stay separate")
    inputs = dict(line.split("  ", 1)[::-1] for line in (frozen / "inputs.sha256").read_text().splitlines())
    pinned = {part: digest(provider / part) for part in REGISTRY}
    for part, pin in (("src/petta_search_machine.c", SEARCH_PIN), ("src/open_equation_machine.c", OPEN_PIN)):
        if digest(provider / part) != pin:
            p.error(f"review changed event ports: {part}")
        pinned[part] = pin
    cmd = ["make", "--no-print-directory", "-s", "-f", "Makefile",
           "-f", HERE / "petta-application-origin.mk", f"FROZEN={frozen}", f"OUTPUT={out}"]
    names = subprocess.check_output([*cmd, "application-objects"], cwd=provider, text=True).splitlines()
    if not names or any(Path(n).is_absolute() or ".." in Path(n).parts or
                        inputs.get(n) != digest(frozen / "inputs" / n) for n in names):
        p.error("the configured inputs have changed")
    if any(inputs.get(n) != digest(frozen / n) for n in ("control", "observed.c")):
        p.error("changed frozen observation")
    cesta = (provider / subprocess.check_output([*cmd, "petta-checked-tool"], cwd=provider,
                                                text=True).strip()).resolve(strict=True)
    open_src = checked_open((provider / "src/open_equation_machine.c").read_text())
    search_src = checked_search((frozen / "observed.c").read_text())
    (out / "src/generated").mkdir(parents=True)
    (out / "lib").mkdir()
    build_registry(provider, out, cesta)
    for name in ("sources", "word", "loans"):
        leaf = f"petta-compiled-checked-{name}.inc"
        shutil.copyfile(HERE / leaf, out / "src" / leaf)
    (out / "src/open.c").write_text(open_src)
    (out / "src/observed.c").write_text(search_src)
    subprocess.run([*cmd, "petta-checked-observer"], cwd=provider, check=True)
    if any(pin != digest(provider / part) for part, pin in pinned.items()):
        raise ValueError("provider changed during the private build")
    files = ("checked", "fault", "open.o", "fault-open.o", "observed.o", "checked-registry.o",
             "src/open.c", "src/observed.c", *REGISTRY)
    (out / "inputs.sha256").write_text(
        "".join(f"{digest(out / part)}  {part}\n" for part in files) +
        f"{inputs['control']}  stock-control\n{digest(frozen / 'inputs.sha256')}  frozen-manifest\n")
    print("compiled checked", digest(out / "checked"), "stock", inputs["control"])


if __name__ == "__main__":
    main()
