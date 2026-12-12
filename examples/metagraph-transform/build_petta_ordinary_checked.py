"""Entry-selected diagnostic of original ordinary PeTTa clause openings."""
import argparse
from pathlib import Path
import shutil
import subprocess

from build_he_checked_visit import append_rows, before
from build_petta_application_observer import digest
from build_petta_compiled_checked import REGISTRY, build_registry
from build_petta_open_origin_observer import PIN, insert

HERE = Path(__file__).resolve().parent
ROUTE = "evaluator.petta-ordinary-opening"
ALIAS_PROVIDER_OBJECTS = {
    "dynamic": ("alias-origin.so", "fault-alias-origin.so"),
    "linked": ("alias-reference.o", "fault-alias-reference.o", "unavailable-alias-origin.o"),
}


def registry(src):
    src = append_rows(src, "(Row 2 FAULT_INJECTION",
        '      (Row 3 PETTA_ORDINARY_SHAPE "unsupported-shape" "the reference cannot compare this opening")\n'
        '      (Row 4 PETTA_ORIGIN_RETIRED "retired-source" "the captured prefix is not the current source")')
    src = append_rows(src, "(Row 4 MG_ACCEPTANCE",
        '      (Row 5 PETTA_ORDINARY_OPENING "petta-ordinary-opening" sequence fresh identity '
        '"selected occurrences and the joint caller and clause image at a reached match")')
    src = append_rows(src, "(Row MG_ACCEPTANCE RESOURCE",
        "      (Row PETTA_ORDINARY_OPENING RESOURCE)\n"
        "      (Row PETTA_ORDINARY_OPENING PETTA_ORDINARY_SHAPE)\n"
        "      (Row PETTA_ORDINARY_OPENING PETTA_ORIGIN_RETIRED)")
    src = append_rows(src, "MG_ACCEPTANCE fast reference true true true false error",
        f'      (Row 5 EVALUATOR_PETTA_ORDINARY_OPENING "{ROUTE}" evaluator\n'
        '        "the original ordinary PeTTa equation choice"\n'
        '        "raw occurrence order and finite first-order opening without body evaluation"\n'
        '        "PeTTaOpenEquationOrigins and ClauseHeadFrameAlignment; observed opening controls"\n'
        '        PETTA_ORDINARY_OPENING fast fast true false true true flag)')
    return append_rows(src, "(Row 15 KERNEL_MG_KNOWN",
        '      (Row 16 PETTA_ORDINARY_WORD EVALUATOR_PETTA_ORDINARY_OPENING "word" '
        '"the original selected projection is an ordered subsequence")\n'
        '      (Row 17 PETTA_ORDINARY_SOURCE EVALUATOR_PETTA_ORDINARY_OPENING "source" '
        '"an inspected candidate has this physical occurrence in the available prefix")\n'
        '      (Row 18 PETTA_ORDINARY_HEAD EVALUATOR_PETTA_ORDINARY_OPENING "head" '
        '"a reached exact head attempt")\n'
        '      (Row 19 PETTA_ORDINARY_IMAGE EVALUATOR_PETTA_ORDINARY_OPENING "image" '
        '"the joint substitution of caller variables and body after the native head merges")')


def instrument(src, *, rigid=False):
    function = "\nstatic bool petta_machine_advance_choice(\n"
    begin = "    if (choice->kind == PETTA_CHOICE_EQUATION) {\n"
    end = "    }\n\n    if (choice->kind == PETTA_CHOICE_PROVIDER) {"
    at = src.index(function)
    start = src.index(begin, at)
    stop = src.index(end, start)
    branch = src[start + len(begin):stop]
    if "goto " in branch:
        raise ValueError("review checked branch dependencies")
    branch = before(branch, "        while (choice->as.equation.next_equation <",
                    """        if (choice->as.equation.next_equation == 0u)
            peo_projection_word(machine, choice);
""")
    branch = before(branch, "            machine->current_source_root = candidate.source_root",
                    "            peo_source_verdict(machine->space, &candidate);\n")
    branch = before(branch, "            PettaEquationMatch match = {0};",
                    """            PeoOpening opened = {0};
            peo_prepare(&opened, search_context_bindings(&machine->search), equation,
                        match_query, source_query ? choice->as.equation.query_source : NULL,
                        choice->as.equation.query_epoch, direct_field_match ? choice_fields : NULL,
                        !alias_match && !directional && !relational_head &&
                        !lhs_contains_cons_constraint && !extends);
""")
    if rigid:
        branch = insert(branch, "!alias_match && !directional && !relational_head &&\n"
                                "                        !lhs_contains_cons_constraint && !extends);",
                                "!alias_match && !relational_head &&\n"
                                "                        !lhs_contains_cons_constraint && !extends);")
        branch = insert(branch, """                CettaTermMatchStatus status = query_rule_visit(
                    &rule, match_query, &machine->heap,
                    petta_equation_capture, &match, &emitted);""",
            """                CettaTermMatchStatus status = cetta_observed_rule_visit(
                    &rule, match_query, &machine->heap,
                    petta_equation_capture, &match, &emitted, &opened.frame);""")
    for anchor, line in (
        ("                if (compiled_status == PETTA_EQUATION_TEMPLATE_C0_CAPACITY) {",
         "                    peo_head_verdict(&opened, false, true);"),
        ("                if (compiled_status == PETTA_EQUATION_TEMPLATE_C0_MISMATCH) {",
         "                    peo_head_verdict(&opened, false, false);"),
        ("                if (slot_status == PETTA_EQUATION_SLOT_CAPACITY) {",
         "                    peo_head_verdict(&opened, false, true);"),
    ):
        branch = insert(branch, anchor, anchor + "\n" + line)
    policy = "            peo_check_visited_policy(&opened, directional, &match);\n" if rigid else ""
    branch = before(branch, "            if (match.capacity) {",
                    policy + "            peo_head_verdict(&opened, match.present, match.capacity);\n")
    branch = before(branch, "                choice->as.equation.matched_equation = true;",
                    """                peo_opening_verdict(&opened, search_context_bindings(&machine->search),
                                    &match, slot_matched);
""")
    dispatch = """#ifndef CETTA_CHECKED_EXECUTION_OFF
        if (CETTA_CHECK_ACTIVE(PEO_ROUTE) && cetta_check_sample(PEO_ROUTE))
            return peo_checked_equation_case(machine, choice, failure, fields);
#endif
"""
    out = src[:start + len(begin)] + dispatch + src[start + len(begin):]
    copy = """
#ifndef CETTA_CHECKED_EXECUTION_OFF
#include "petta-ordinary-symbolic-opening.inc"
#include "petta-ordinary-source-word.inc"
static __attribute__((cold, noinline)) bool peo_checked_equation_case(
    PettaMachineImpl *machine, PettaChoice *choice, PettaMachineStep *failure,
    const PettaSpaceQueryView *fields) {
""" + branch + "}\n#endif\n"
    if rigid:
        copy = before(copy, '#include "petta-ordinary-symbolic-opening.inc"\n',
                      '#define PEO_CHECK_DIRECTIONAL 1\n#include "observed-rule-visit.h"\n')
    return insert(out, function, copy + function)


def retained_registry(src):
    src = append_rows(registry(src), "(Row 19 PETTA_ORDINARY_IMAGE",
        '      (Row 20 PETTA_ORDINARY_RETAINED EVALUATOR_PETTA_ORDINARY_OPENING "retained" '
        '"a retired occurrence checked against its original slot and witnessed syntax")')
    return append_rows(src, "(Row 20 PETTA_ORDINARY_RETAINED",
        '      (Row 21 PETTA_ORDINARY_LINKED EVALUATOR_PETTA_ORDINARY_OPENING "linked" '
        '"the original linked occurrence visits in cursor order, before catalogue selection")\n'
        '      (Row 22 PETTA_ORDINARY_LINKED_RETAINED EVALUATOR_PETTA_ORDINARY_OPENING "linked-retained" '
        '"an old choice checked against an entry-visible member after the lookup view changed")\n'
        '      (Row 23 PETTA_ORDINARY_ALIAS_WORD EVALUATOR_PETTA_ORDINARY_OPENING "alias-word" '
        '"the reached composed coordinates of the original alias-filtered word")\n'
        '      (Row 24 PETTA_ORDINARY_ALIAS_ORIGIN EVALUATOR_PETTA_ORDINARY_OPENING "alias-origin" '
        '"a reached alias rank keeps its original physical coordinate, including on retry")\n'
        '      (Row 25 PETTA_ORDINARY_ALIAS_ADMISSION EVALUATOR_PETTA_ORDINARY_OPENING "alias-admission" '
        '"whether the raw declarations admit the native alias branch, including absence")\n'
        '      (Row 26 PETTA_ORDINARY_ALIAS_CACHE_WORD EVALUATOR_PETTA_ORDINARY_OPENING "alias-cache-word" '
        '"the live alias word at a cache hit, without a new physical attestation")')


def retained_search(src, *, rigid=False):
    src = instrument(src, rigid=rigid)
    src = insert(src, '#include "petta-ordinary-source-word.inc"',
                 '#include "petta-ordinary-source-word.inc"\n'
                 '#include "petta-retained-opening-book.h"\n'
                 '#include "petta-ordinary-retained-read.inc"')
    src = insert(insert(src,
        "            peo_projection_word(machine, choice);",
        "            peo_attest_word(machine->space, choice, peo_projection_word(machine, choice));"),
        "            peo_source_verdict(machine->space, &candidate);",
        "            peo_check_choice_source(machine->space, choice, selected_index, &candidate);")
    src = before(src, "    PettaCandidateSnapshotLease candidate_lease = {0};",
        """#ifndef CETTA_CHECKED_EXECUTION_OFF
    SpaceReadToken linked_entry;
    bool watch_linked_entry = CETTA_CHECK_ACTIVE(PEO_ROUTE);
    if (watch_linked_entry)
        linked_entry = peo_linked_begin(machine->space);
#endif
""")
    return before(src, "    const PettaEquationCandidate *source_candidates =\n",
        """#ifndef CETTA_CHECKED_EXECUTION_OFF
    if (__builtin_expect(watch_linked_entry, 0) && linked_entry.instance_id)
        peo_attest_linked(machine->space, linked_entry, &candidate_lease);
#endif
""")


def retained_program(src):
    # Each hook sees the original owner while it is live. Reclamation clears
    # identity before its address can be returned by a later allocation.
    prefix = """#ifndef CETTA_CHECKED_EXECUTION_OFF
#include "checked.h"
#include "petta-retained-opening-book.h"
#include "petta-alias-origin.h"
#define PEO_RETAIN_WATCH CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING)
#endif
"""

    def hook(text, point, statement, after=False):
        guarded = "#ifndef CETTA_CHECKED_EXECUTION_OFF\n" + statement + "\n#endif\n"
        return insert(text, point, point + guarded if after else guarded + point)

    src = hook(src, "        free(storage->items);",
               "        if (PEO_RETAIN_WATCH) peo_book_release_source(storage);")
    src = hook(src, "    free(lease->owned_items);",
               "    if (lease->owned_items && PEO_RETAIN_WATCH) peo_book_alias_forget(lease->owned_items);")
    dest = "    lease->storage = petta_equation_storage_take(items, lease->len);\n"
    src = hook(src, dest,
               "    if (lease->owned_items && PEO_RETAIN_WATCH)\n"
               "        peo_book_alias_pin(lease->owned_items, lease->storage, lease->len);", after=True)
    src = hook(src, "        p->owned = owned;\n",
               "        if (PEO_RETAIN_WATCH) peo_book_promoted(p, p->len);", after=True)
    src = hook(src, "    PettaCandidateSnapshotStorage *source = p->source;\n",
               "    if (PEO_RETAIN_WATCH) peo_book_project(p, source, entries, first, len);", after=True)
    src = hook(src, "    pthread_mutex_lock(&projection->lock);\n    PettaCandidateSnapshotStorage *source = projection->source;",
               "    if (PEO_RETAIN_WATCH) peo_book_release_projection(projection);")
    live = """    typedef struct {
        Atom *equation;
        SpaceEquationOccurrenceId occurrence;
    } PettaLiveEquation;
"""
    src = insert(src, live, "")
    src = before(src, "static bool petta_program_candidate_snapshot_lease_from_entry(",
        """typedef struct {
    Atom *equation;
    SpaceEquationOccurrenceId occurrence;
} PettaLiveEquation;
#ifndef CETTA_CHECKED_EXECUTION_OFF
#include "petta-linked-equation-inventory.inc"
#endif

""")
    src = hook(src, "    bool *used = actual_len\n",
        """    if (PEO_RETAIN_WATCH && !alias_selected && space_has_dependencies(space) &&
        cetta_check_sample(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING))
        peo_linked_inventory(space, source, head, admitted_forms, actual, actual_len);""")
    at_alias = "    SpaceTheoryView theory_view = space_theory_view_open(space);\n"
    branch = src.index("    PettaLiveEquation *actual = NULL;")
    stop = src.index("    bool *used = actual_len\n", branch)
    src = src[:branch] + before(src[branch:stop], at_alias,
        """#ifndef CETTA_CHECKED_EXECUTION_OFF
    __attribute__((cleanup(peo_alias_dispose))) PeoAliasCapture *alias_capture = NULL;
#endif
""") + src[stop:]
    cached = """        if (stats) {
            stats->cache_hits = 1u;
            stats->candidates_emitted = cached->len;
        }
        return true;"""
    src = insert(src, cached, cached.replace("        return true;", """#ifndef CETTA_CHECKED_EXECUTION_OFF
        if ((admitted_forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) && PEO_RETAIN_WATCH &&
            cetta_check_sample(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING))
            peo_alias_cached(space, source, head, admitted_forms, lease);
#endif
        return true;"""))
    admission = """    if ((admitted_forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        space_alias_head_in_carrier(space, head)) {"""
    src = insert(src, admission, """#ifndef CETTA_CHECKED_EXECUTION_OFF
    bool alias_selected = (admitted_forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        space_alias_head_in_carrier(space, head);
    if ((admitted_forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) && PEO_RETAIN_WATCH &&
        cetta_check_sample(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING))
        alias_capture = peo_alias_begin(space, source, head, admitted_forms, alias_selected);
    if (alias_selected) {
#else
""" + admission + "\n#endif")
    # Keep the native selection mode for the repaired catalogue's stamp.
    # The observer's entry admission may not replace the collector's result.
    selection_mode = "&via_alias" if "\n    bool via_alias = false;\n" in src else "NULL"
    collect = f"""        if (!space_theory_view_collect_head_rules(
                &theory_view, head, admitted_forms, &alias_eqs, &alias_len,
                {selection_mode}))
            return false;"""
    src = insert(src, collect, f"""#ifndef CETTA_CHECKED_EXECUTION_OFF
        bool collected = space_theory_view_collect_head_rules(
                &theory_view, head, admitted_forms, &alias_eqs, &alias_len, {selection_mode});
        if (alias_capture)
            peo_alias_finish(alias_capture, collected, alias_eqs, alias_len);
        if (!collected)
            return false;
#else
""" + collect + """
#endif""")
    end = "        lease->owned_items = items;\n    }\n    return true;\n}"
    src = insert(src, end, """        lease->owned_items = items;
    }
#ifndef CETTA_CHECKED_EXECUTION_OFF
    if (alias_capture)
        peo_alias_attach(alias_capture, lease);
#endif
    return true;
}""")
    return prefix + src


def retained_alias(src):
    a = src.index("bool space_alias_collect_head_rules(")
    b = src.index("/* ── Candidate Atoms for eq:match", a)
    original = src[a:b]
    traced = original.replace("bool space_alias_collect_head_rules(",
        "static __attribute__((cold, noinline)) bool peo_alias_collect_located(", 1)
    traced = insert(traced, "        Atom *atom = space_view_get_at64(s, i);", """
        PeoAliasLanding landing = {0};
        Atom *atom = peo_alias_located_view_at(s, i, &landing);""".lstrip("\n"))
    traced = before(traced, "        items[len++] = atom;",
        "        peo_alias_visit(s, head, len, i, landing);\n")
    dispatch = before(original, "    if (out_equations)", """#ifndef CETTA_CHECKED_EXECUTION_OFF
    if (CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_PETTA_ORDINARY_OPENING) && peo_alias_tracks(s, head))
        return peo_alias_collect_located(s, head, admitted_forms, out_equations, out_count);
#endif
""")
    headers = """#ifndef CETTA_CHECKED_EXECUTION_OFF
#include "checked.h"
#include "petta-alias-origin.h"
#endif
"""
    return headers + src[:a] + "#ifndef CETTA_CHECKED_EXECUTION_OFF\n" + traced + "#endif\n" + dispatch + src[b:]


def retained_space(src):
    """Build located versions of the existing two readers, with no new
    tests or arguments in their ordinary entries. The chosen occurrence
    supplies the atom; obtaining its landing never does a second lookup."""
    def definition(signature):
        at = src.index("\n" + signature) + 1
        return src[at:src.index("\n}\n", at) + 2]

    local = definition("Atom *space_get_at64(const Space *s, CettaIndex idx) {")
    local = insert(local, "Atom *space_get_at64(const Space *s, CettaIndex idx) {",
        "static __attribute__((cold, noinline)) Atom *peo_alias_located_at(\n"
        "        const Space *s, CettaIndex idx, PeoAliasLanding *landing) {")
    local = insert(local, "    if (!space_has_overlay_base(s)) {",
        "    if (!space_has_overlay_base(s)) {\n        *landing = (PeoAliasLanding){s, idx};")
    local = insert(local, "return space_get_at64(s->overlay_base, raw);",
        "return peo_alias_located_at(s->overlay_base, raw, landing);")
    local = before(local, "    if (__builtin_expect(s->native.decorations != NULL, 0)) {\n"
                          "        CettaIndex local = idx - base_visible;",
        "    *landing = (PeoAliasLanding){s, idx - base_visible};\n")

    view = definition("Atom *space_view_get_at64(const Space *s, CettaIndex index) {")
    view = insert(view, "Atom *space_view_get_at64(const Space *s, CettaIndex index) {",
        "__attribute__((cold, noinline)) Atom *peo_alias_located_view_at(\n"
        "        const Space *s, CettaIndex index, PeoAliasLanding *landing) {")
    view = insert(view, "return space_get_at64(s, index);", "return peo_alias_located_at(s, index, landing);")
    view = insert(view, "return space_get_at64(dependency, begin + index);",
        "return peo_alias_located_at(dependency, begin + index, landing);")
    return src + '\n#ifndef CETTA_CHECKED_EXECUTION_OFF\n#include "petta-alias-origin.h"\n' + local + "\n" + view + "\n#endif\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("provider", type=Path)
    p.add_argument("frozen", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--retain-sources", action="store_true", help="check retired catalogue and projection slots")
    p.add_argument("--alias-provider", choices=tuple(ALIAS_PROVIDER_OBJECTS), default="dynamic",
                   help="choose the sibling shared library or the optional linked alias checker")
    a = p.parse_args()
    if not a.retain_sources and a.alias_provider != "dynamic":
        p.error("the linked checker is part of the retained source build")
    provider, frozen, out = a.provider.resolve(strict=True), a.frozen.resolve(strict=True), a.output.resolve()
    if out.exists() or any(out.is_relative_to(path) or path.is_relative_to(out)
                           for path in (provider, frozen)) or frozen.is_relative_to(provider):
        p.error("output, frozen input, and provider must stay separate")
    cmd = ["make", "--no-print-directory", "-s", "-f", "Makefile",
           "-f", HERE / "petta-application-origin.mk", f"FROZEN={frozen}", f"OUTPUT={out}",
           f"PEO_ALIAS_PROVIDER={a.alias_provider}"]
    inputs = dict(line.split("  ", 1)[::-1] for line in (frozen / "inputs.sha256").read_text().splitlines())
    names = subprocess.check_output([*cmd, "application-objects"], cwd=provider, text=True).splitlines()
    if not names or any(Path(n).is_absolute() or ".." in Path(n).parts or
                        inputs.get(n) != digest(frozen / "inputs" / n) for n in names):
        p.error("the configured inputs have changed")
    source_files = ("src/petta_search_machine.c",) + (
        ("src/petta_program.c", "src/space_alias.c", "src/space.c") if a.retain_sources else ())
    pinned = {part: digest(provider / part) for part in (*REGISTRY, *source_files)}
    if pinned["src/petta_search_machine.c"] != PIN or inputs.get("control") != digest(frozen / "control"):
        p.error("review changed native entry or frozen control")
    cesta = (provider / subprocess.check_output([*cmd, "petta-checked-tool"], cwd=provider,
                                                 text=True).strip()).resolve(strict=True)
    rewrite = retained_search if a.retain_sources else instrument
    observed = rewrite((provider / "src/petta_search_machine.c").read_text())
    (out / "src/generated").mkdir(parents=True)
    (out / "lib").mkdir()
    build_registry(provider, out, cesta, render=retained_registry if a.retain_sources else registry)
    includes = ("petta-ordinary-symbolic-opening.inc", "petta-ordinary-source-word.inc")
    if a.retain_sources:
        includes += ("petta-retained-opening-book.h", "petta-retained-opening-book.c", "petta_retained_book_control.c",
                     "petta-linked-equation-inventory.inc",
                     "petta-alias-origin.h", "petta-alias-origin.c", "petta-alias-origin-entry.c",
                     "petta-alias-reference.inc",
                     "petta-ordinary-retained-read.inc", "petta_alias_overlay_control.c",
                     "petta_alias_mask_cache_control.c")
        (out / "src/program.c").write_text(retained_program((provider / "src/petta_program.c").read_text()))
        (out / "src/alias.c").write_text(retained_alias((provider / "src/space_alias.c").read_text()))
        (out / "src/space-landings.c").write_text(retained_space((provider / "src/space.c").read_text()))
    for leaf in includes:
        shutil.copyfile(HERE / leaf, out / "src" / leaf)
    (out / "src/ordinary.c").write_text(observed)
    subprocess.run([*cmd, "petta-retained-checked" if a.retain_sources else "petta-ordinary-checked"],
                   cwd=provider, check=True)
    if any(pin != digest(provider / part) for part, pin in pinned.items()):
        raise ValueError("provider changed during the private build")
    files = ("checked", "fault", "ordinary.o", "fault-ordinary.o", "checked-registry.o",
             "src/ordinary.c", *("src/" + leaf for leaf in includes), *REGISTRY)
    if a.retain_sources:
        files += ("src/program.c", "program.o", "fault-program.o", "retained-book.o", "retained-book-control", "out-program.text",
                  "out-plain-program.text", "out-ordinary.text", "out-plain.text",
                  "src/alias.c", "src/space-landings.c", "space-landings.o", "out-space.text", "out-plain-space.text",
                  "alias.o", "alias-origin.o", "fault-alias-origin.o",
                  *ALIAS_PROVIDER_OBJECTS[a.alias_provider],
                  *(("without-alias-provider",) if a.alias_provider == "linked" else ()),
                  "alias-overlay-control", "fault-alias-overlay-control",
                  "alias-mask-cache-control",
                  "out-alias.text", "out-plain-alias.text")
    (out / "inputs.sha256").write_text(
        "".join(f"{digest(out / part)}  {part}\n" for part in files) +
        f"{inputs['control']}  stock-control\n{digest(frozen / 'inputs.sha256')}  frozen-manifest\n")
    print("ordinary checked", digest(out / "checked"), "stock", inputs["control"])


if __name__ == "__main__":
    main()
