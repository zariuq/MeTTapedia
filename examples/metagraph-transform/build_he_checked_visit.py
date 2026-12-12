"""Private relink of the original HE visitor with a bounded read-only checker."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess

from build_he_equation_check_pair import HERE, PIN
from build_petta_application_observer import digest
from build_petta_open_origin_observer import insert

ROUTE = "evaluator.he-equation-visit"


def before(text, anchor, code):
    return insert(text, anchor, code + anchor)


def append_rows(text, prefix, rows):
    matches = [line for line in text.splitlines() if line.lstrip().startswith(prefix)]
    if len(matches) != 1:
        raise ValueError(f"review registry anchor {prefix!r}")
    line = matches[0]
    cell = line.rstrip(")")
    if len(line) - len(cell) < 3:
        raise ValueError(f"not the final row: {line!r}")
    return insert(text, line, cell + ")\n" + rows + line[len(cell) + 1:])


def registry(text, *, alongside_petta=False):
    if alongside_petta:
        # A combined registry keeps all existing named PeTTa values and
        # shares the two already registered causes with the HE checker.
        text = append_rows(text, "(Row 5 PETTA_CHANGED",
            '      (Row 6 PLAN_OVERRIDE "plan-override" "planned operands have no checked common source-to-slot renaming")')
        schema_anchor = "(Row 6 PETTA_COMPILED_ORIGIN"
        cause_anchor = "(Row PETTA_COMPILED_ORIGIN PETTA_CHANGED"
        route_anchor = "PETTA_COMPILED_ORIGIN fast fast true false true true flag"
        point_anchor = "(Row 29 PETTA_COMPILED_LOAN"
        shape, changed = "PETTA_ORDINARY_SHAPE", "PETTA_CHANGED"
        route_index, point_index = 7, 30
    else:
        text = append_rows(text, "(Row 2 FAULT_INJECTION",
            '      (Row 3 UNSUPPORTED_SHAPE "unsupported-shape" "syntax or a lookup member is outside the checked symbolic region")\n'
            '      (Row 4 PLAN_OVERRIDE "plan-override" "planned operands have no checked common source-to-slot renaming")\n'
            '      (Row 5 CHANGED_READ "changed-read" "the reached space changed during the observed visit")')
        schema_anchor = "(Row 4 MG_ACCEPTANCE"
        cause_anchor = "(Row MG_ACCEPTANCE RESOURCE"
        route_anchor = "MG_ACCEPTANCE fast reference true true true false error"
        point_anchor = "(Row 15 KERNEL_MG_KNOWN"
        shape, changed = "UNSUPPORTED_SHAPE", "CHANGED_READ"
        route_index, point_index = 5, 16
    text = append_rows(text, schema_anchor,
        f'      (Row {route_index} HE_EQUATION_VISIT "he-equation-visit" bag fresh identity '
        '"qualified original occurrences, freshly opened symbolic syntax and projected caller bindings; '
        'member and visibility-phase order; observes native stop separately")')
    text = append_rows(text, cause_anchor,
        "      (Row HE_EQUATION_VISIT RESOURCE)\n"
        f"      (Row HE_EQUATION_VISIT {shape})\n"
        "      (Row HE_EQUATION_VISIT PLAN_OVERRIDE)\n"
        f"      (Row HE_EQUATION_VISIT {changed})")
    text = append_rows(text, route_anchor,
        f'      (Row {route_index} EVALUATOR_HE_EQUATION_VISIT "{ROUTE}" evaluator\n'
        '        "the original ordinary HE equation visitor"\n'
        '        "bounded symbolic scan at each reached member; no execution of result syntax"\n'
        '        "HEEquationEmission and HEOwnEquationReceipts; native visit and mutation controls"\n'
        '        HE_EQUATION_VISIT fast fast true false true true flag)')
    return append_rows(text, point_anchor,
        f'      (Row {point_index} HE_EQUATION_COMPLETE EVALUATOR_HE_EQUATION_VISIT "complete" '
        '"all reached reference offers present on an ordinary producer return")\n'
        f'      (Row {point_index + 1} HE_EQUATION_STOPPED EVALUATOR_HE_EQUATION_VISIT "stopped" '
        '"original visitor stopped; checks reached offers but does not assert exhaustion")\n'
        f'      (Row {point_index + 2} HE_EQUATION_NO_OBSERVATION EVALUATOR_HE_EQUATION_VISIT "no-observation" '
        '"checker unavailable before the original visit begins")\n'
        f'      (Row {point_index + 3} HE_EQUATION_PLANNED_OFFER EVALUATOR_HE_EQUATION_VISIT "planned-offer" '
        '"qualified original offer using a common renaming of the stored head and body")')


def switch(code):
    return "#ifndef CETTA_CHECKED_EXECUTION_OFF\n" + code + "#endif\n"


def instrument_events(text):
    sink = "typedef struct QueryResultSink {\n"
    text = insert(text, sink, sink + switch("    struct HeReadCheck *he_check;\n"))
    end = "} QueryResultSink;\n"
    text = insert(text, end, end + '#include "he-equation-checked-read.inc"\n')
    zero = "    sink->stop = false;"
    if text.count(zero) != 2:
        raise ValueError("review the two sink initializers")
    text = text.replace(zero, switch("    sink->he_check = NULL;\n") + zero)
    collected = """        if (!query_results_push_move(sink->results, result, bindings))
            return false;
        sink->emitted++;
        return true;"""
    text = insert(text, collected, collected.replace("        return true;", switch(
        "        if (__builtin_expect(sink->he_check != NULL, 0))\n"
        "            he_read_offer(sink->he_check, result,\n"
        "                          &sink->results->items[sink->results->len - 1u].bindings);\n") +
        "        return true;"))
    visitor = "    if (!sink->visitor)\n        return false;\n    sink->emitted++;\n"
    text = insert(text, visitor, visitor + switch(
        "    if (__builtin_expect(sink->he_check != NULL, 0))\n"
        "        he_read_offer(sink->he_check, result, bindings);\n"))
    veto = """    if (sink->candidate_plan &&
        !query_result_sink_candidate_plan(
            sink, query_bucket_equation_at(s, bucket, position), &plan))
        return;"""
    text = insert(text, veto, veto.removesuffix("\n        return;") + " {\n" + switch(
        "        if (__builtin_expect(sink->he_check != NULL, 0))\n"
        "            he_read_veto(sink->he_check, s, bucket, position);\n") + "        return;\n    }")
    attempt = "    bool emitted = stored\n        ? query_equation_emit_stored("
    text = before(text, attempt, switch(
        "    if (__builtin_expect(sink->he_check != NULL, 0))\n"
        "        he_read_attempt(sink->he_check, s, bucket, position, epoch, &plan);\n"))
    member = """                       QueryResultSink *sink, bool own_only) {
    if (space_has_overlay_base(s)) {"""
    text = insert(text, member, member.replace("    if (space_has_overlay_base(s)) {", switch(
        "    if (__builtin_expect(sink->he_check != NULL, 0))\n"
        "        he_scan_member(sink->he_check, s, query, own_only);\n") + "    if (space_has_overlay_base(s)) {"))
    member_exit = """        query_visible_var_set_free(&visible);
        return;
    }
    /* Use head-symbol index"""
    text = insert(text, member_exit, member_exit.replace("        return;\n", switch(
        "        if (__builtin_expect(sink->he_check != NULL, 0))\n"
        "            he_decline(sink->he_check, HE_RESOURCE);\n") + "        return;\n"))
    leave = """    query_visible_var_set_free(&visible);
}

/* A module space answers its own equations, then each imported module's"""
    text = insert(text, leave, leave.replace("}\n\n/*", switch(
        "    if (__builtin_expect(sink->he_check != NULL, 0))\n"
        "        he_member_end(sink->he_check, sink->stop);\n") + "}\n\n/*"))
    begin = """    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_QUERY_EQUATIONS);
    query_equations_member(s, query, a, sink, false);"""
    text = before(text, begin, switch(
        "    sink->he_check = he_read_begin(s);\n"))
    finish = """        query_equations_dependencies(s, query, a, sink);
    return sink->emitted;"""
    text = insert(text, finish, finish.replace("    return sink->emitted;", switch(
        "    if (__builtin_expect(sink->he_check != NULL, 0))\n"
        "        he_read_end(sink->he_check, sink->stop, sink->emitted);\n") + "    return sink->emitted;"))
    # The checked sink field and all observations compile out. The original
    # brace-less veto is restored by comparing compiler output, not by sharing
    # the modified object with the frozen control.
    return '#include "checked.h"\n' + text


def instrument_entry(text):
    start = "typedef struct QueryResultSink {\n"
    end = "CettaCount query_equations_visit(Space *s, Atom *query, Arena *a,"
    shared = text[text.index(start):text.index(end)]
    diagnostic = instrument_events(text)
    diagnostic = diagnostic[diagnostic.index(start):diagnostic.index(end)]
    diagnostic = insert(diagnostic, switch("    sink->he_check = he_read_begin(s);\n"), "")
    # Generate the diagnostic specialization from the same visitor. The
    # untouched functions stay available for both the ordinary and unsampled
    # path. There is no independently maintained evaluator implementation.
    symbols = """QueryResultSink query_result_sink_init_collect query_result_sink_init_visit
        query_result_sink_candidate_plan query_result_sink_emit query_bucket_equation_at
        eq_bucket_entry_in_pass query_bucket_observe query_bucket_legacy query_bucket
        query_equation_emit_stored query_equation_emit_decoded_epoch
        query_equation_match_decoded_epoch query_equation_emit_decoded_plan_epoch
        query_equation_emit_candidate_plan_epoch query_equations_core_overlay
        query_equations_member query_equations_dependencies query_equations_core""".split()
    pattern = r"\b(" + "|".join(symbols) + r")\b"
    diagnostic = re.sub(pattern, lambda match: "he_diagnostic_" + match[0], diagnostic)
    for form in ("void he_diagnostic_query_result_sink_init_collect(",
                 "void he_diagnostic_query_result_sink_init_visit(",
                 "bool he_diagnostic_query_equation_emit_decoded_epoch("):
        diagnostic = diagnostic.replace(form, "__attribute__((unused)) " + form)
    dispatch = """static __attribute__((cold, noinline)) CettaCount he_checked_entry(
    Space *space, Atom *query, Arena *arena, QueryResultSink *original) {
    HeReadCheck *check = he_read_begin(space);
    if (!check)
        return query_equations_core(space, query, arena, original);
    he_diagnostic_QueryResultSink selected = {
        .he_check = check,
        .results = original->results,
        .visitor = original->visitor,
        .visitor_ctx = original->visitor_ctx,
        .candidate_plan = original->candidate_plan,
        .candidate_plan_ctx = original->candidate_plan_ctx,
        .emitted = original->emitted,
        .stop = original->stop,
    };
    CettaCount n = he_diagnostic_query_equations_core(space, query, arena, &selected);
    original->emitted = selected.emitted;
    original->stop = selected.stop;
    return n;
}

static inline __attribute__((always_inline)) CettaCount he_query_entry(
    Space *space, Atom *query, Arena *arena, QueryResultSink *sink) {
    if (CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_EQUATION_VISIT))
        return he_checked_entry(space, query, arena, sink);
    return query_equations_core(space, query, arena, sink);
}
"""
    anchors = "query_equations_core(s, query, a, &sink)"
    if text.count(anchors) != 3:
        raise ValueError("review the checked visitor entry points")
    text = text.replace(anchors, "he_query_entry(s, query, a, &sink)")
    return '#include "checked.h"\n' + insert(text, shared, shared +
        "#ifndef CETTA_CHECKED_EXECUTION_OFF\n" + diagnostic + dispatch +
        "#else\n#define he_query_entry query_equations_core\n#endif\n\n")


def execute():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider", type=Path)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--layout", choices=("entry","per-event"), default="entry")
    a = parser.parse_args()
    provider = a.provider.resolve(strict=True)
    frozen = a.frozen.resolve(strict=True)
    out = a.output.resolve()
    if out.exists() or out.is_relative_to(provider) or out.is_relative_to(frozen) or frozen.is_relative_to(provider):
        parser.error("private output and frozen inputs must stay separate from the provider")
    source = provider / "src/space.c"
    if digest(source) != PIN:
        parser.error("review the changed HE query and visitor boundaries")
    manifest = dict((line.split("  ", 1)[1], line.split("  ", 1)[0])
                    for line in (frozen / "inputs.sha256").read_text().splitlines())
    cmd = ["make", "--no-print-directory", "-s", "-f", "Makefile",
           "-f", HERE / "he-application-origin.mk", f"FROZEN={frozen}", f"OUTPUT={out}"]
    names = subprocess.check_output([*cmd, "he-origin-inputs"], cwd=provider, text=True).splitlines()
    if not names or any(Path(n).is_absolute() or ".." in Path(n).parts or
                        manifest.get(n) != digest(frozen / "inputs" / n) for n in names):
        parser.error("the configured link is not the frozen input set")
    cesta = Path(subprocess.check_output([*cmd, "he-checked-tool"], cwd=provider, text=True).strip())
    cesta = (provider / cesta).resolve(strict=True)
    if not cesta.is_file():
        parser.error("missing existing Cesta tool")
    if manifest.get("control") != digest(frozen / "control"):
        parser.error("changed frozen guest control")

    registry_files = ("lib/checked_routes.data", "src/checked_routes.export", "src/checked.h",
                      "src/checked.c", "src/generated/checked_routes.generated.h")
    pinned = {part: digest(provider / part) for part in registry_files}
    (out / "lib").mkdir(parents=True)
    (out / "src/generated").mkdir(parents=True)
    for part in registry_files[1:-1]:
        shutil.copyfile(provider / part, out / part)
    table = out / registry_files[0]
    table.write_text((provider / registry_files[0]).read_text())
    old_header = out / registry_files[4]
    export = [cesta, "export-header", "checked_routes.export", "-o"]
    subprocess.run([*export, old_header], cwd=out / "src", check=True)
    if pinned[registry_files[4]] != digest(old_header):
        parser.error("Cesta does not reproduce the frozen checked registry")
    table.write_text(registry(table.read_text()))
    subprocess.run([cesta, "tables", "check", table], cwd=out, check=True, stdout=subprocess.DEVNULL)
    subprocess.run([*export, old_header], cwd=out / "src", check=True)
    # Appending entries keeps the numeric values in other, unmodified link units.
    prior_enums = (provider / registry_files[4]).read_text()
    next_enums = old_header.read_text()
    enumerator = r"^    (CETTA_CHECK_[A-Z0-9_]+ = [0-9]+)"
    if any(entry not in re.findall(enumerator, next_enums, re.M)
           for entry in re.findall(enumerator, prior_enums, re.M)
           if not entry.split(" = ")[0].endswith("_COUNT")):
        raise ValueError("relink a consumer of a changed registry value")
    instrument = instrument_entry if a.layout == "entry" else instrument_events
    (out / "src/space.c").write_text(instrument(source.read_text()))
    shutil.copyfile(HERE / "he-equation-checked-read.inc", out / "src/he-equation-checked-read.inc")
    subprocess.run([*cmd, "he-checked-visit", "he-checked-boundary"], cwd=provider, check=True)
    if digest(source) != PIN or any(pinned[n] != digest(provider / n) for n in pinned):
        raise ValueError("provider changed during the private build")
    names = ["control", "checked-visit", "fault-visit", "checked-guest", "out-guest",
             "boundary-control", "boundary-checked", "boundary-out", "checked-space.o",
             "fault-space.o", "out-space.o", "plain-space.o", "checked-registry.o",
             "out-registry.o", "src/space.c", "src/he-equation-checked-read.inc",
             registry_files[0], registry_files[4]]
    lines = [f"{digest(out / part)}  {part}" for part in names]
    lines += [f"{PIN}  original-space", f"{digest(frozen / 'inputs.sha256')}  frozen-manifest",
              f"{manifest['control']}  guest-control"]
    (out / "inputs.sha256").write_text("\n".join(lines)+"\n")
    print("checked control", digest(out / "control"), "checked guest", digest(out / "checked-guest"))


if __name__ == "__main__":
    execute()
