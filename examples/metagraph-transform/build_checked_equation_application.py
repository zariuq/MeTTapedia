"""Build a private HE and PeTTa equation check on one repaired provider."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess

from build_he_checked_visit import append_rows, instrument_entry, registry as he_registry
from build_he_admitted_check import EVAL_PIN, eval_port, points, space_ports
from build_he_equation_check_pair import HERE, PIN
import build_he_prepared_delivery as delivery
from build_he_prepared_origin_observer import PIN as PREPARED_PIN, instrument_trails
from build_petta_application_observer import digest
from build_petta_compact_checked import combined_registry, compact_search
from build_petta_compiled_checked import REGISTRY, build_registry
from build_petta_compiled_origin_observer import SEARCH_PIN
from build_petta_open_origin_observer import insert
from build_petta_ordinary_checked import retained_alias, retained_program, retained_search, retained_space


PATCHES = (
    ("petta-carried-occurrence-evidence.patch",
     "6a5e82f0bb49a18e765682be858f305191c3a60105ca371c195f8e70789d7901"),
    ("petta-alias-selection-footprint.patch",
     "0eabd512673a77b15644eb4431b6f1e3f7f38b42d69d27481922a6c1f6b70fd1"),
)
REPAIR = ("space.c", "space_alias.h", "space_alias.c", "petta_program.c")
OBJECTS = ("stock-open.o", "audited-open.o", "audited-fault-open.o", "tail.o", "retained-book.o")
PE_INCLUDES = (
    "petta-ordinary-symbolic-opening.inc", "petta-ordinary-source-word.inc",
    "petta-retained-opening-book.h", "petta-ordinary-retained-read.inc",
    "petta-linked-equation-inventory.inc", "petta-alias-origin.h",
)


def manifest(directory):
    rows = (directory / "inputs.sha256").read_text().splitlines()
    pins = dict(row.split("  ", 1)[::-1] for row in rows)
    if len(pins) != len(rows):
        raise ValueError("ambiguous input manifest")
    return pins


def match(path, pin):
    if not pin or digest(path) != pin:
        raise ValueError(f"input differs from the qualified source: {path.name}")


def append_only(before, after):
    enumerators = r"^    (CETTA_CHECK_[A-Z0-9_]+) = ([0-9]+)"
    old, new = (dict(re.findall(enumerators, header, re.M)) for header in (before, after))
    # An agreement/disagreement ignores the cause sentinel. A not-covered
    # event uses a named cause. Only the registry owns count-sized objects.
    if not old or any(new.get(key) != value for key, value in old.items()
                      if not key.endswith("_COUNT")):
        raise ValueError("an existing named checked-route value changed")


def render(base):
    return he_registry(combined_registry(base), alongside_petta=True)


def petta_rigid_points(rows):
    return append_rows(rows, "(Row 37 HE_ADMITTED_NO_OBSERVATION",
        '      (Row 38 PETTA_RIGID_HEAD EVALUATOR_PETTA_ORDINARY_OPENING "rigid-head" '
        '"reached directional attempt; no caller binding is exported")\n'
        '      (Row 39 PETTA_RIGID_IMAGE EVALUATOR_PETTA_ORDINARY_OPENING "rigid-image" '
        '"exact protected caller identities and original rule-local frame")')


def he_open_points(rows):
    return append_rows(rows, "(Row 39 PETTA_RIGID_IMAGE",
        '      (Row 40 HE_BOTH_OPEN_OFFER EVALUATOR_HE_EQUATION_VISIT "both-open-offer" '
        '"original two-sided symbolic opening; anchored joint body and caller images")')


def he_prepared_source_rows(rows):
    rows = append_rows(rows, "(Row 6 PLAN_OVERRIDE",
        '      (Row 7 PREPARED_SOURCE_UNCOVERED "unsupported-prepared-source" '
        '"no comparable bounded source census at the original preparation")')
    rows = append_rows(rows, '(Row 7 HE_EQUATION_VISIT',
        '      (Row 8 HE_PREPARED_SOURCE "he-prepared-source" sequence none identity '
        '"original discovered compiled rule occurrences by member and rank; does not execute body syntax")')
    rows = append_rows(rows, '(Row HE_EQUATION_VISIT PETTA_CHANGED',
        '      (Row HE_PREPARED_SOURCE RESOURCE)\n'
        '      (Row HE_PREPARED_SOURCE PETTA_CHANGED)\n'
        '      (Row HE_PREPARED_SOURCE PREPARED_SOURCE_UNCOVERED)')
    rows = append_rows(rows, 'HE_EQUATION_VISIT fast fast true false true true flag',
        '      (Row 8 EVALUATOR_HE_PREPARED_SOURCE "evaluator.he-prepared-source" evaluator\n'
        '        "the original prepared answer producer and its compiled occurrence slots"\n'
        '        "an independent bounded scan of visible raw ordinary rules at compilation"\n'
        '        "original occurrence identities; prepared selection, imports and duplicate-rank controls"\n'
        '        HE_PREPARED_SOURCE fast fast true false true false flag)')
    return append_rows(rows, '(Row 40 HE_BOTH_OPEN_OFFER',
        '      (Row 41 HE_PREPARED_SOURCE_WORD EVALUATOR_HE_PREPARED_SOURCE "source-word" '
        '"one compiled head and the reference word at its read")\n'
        '      (Row 42 HE_PREPARED_SELECTED_SOURCE EVALUATOR_HE_PREPARED_SOURCE "selected-source" '
        '"origin of one reached original selection; no claim about the body result or later alternatives")')


def he_prepared_attempt_rows(rows):
    rows = append_rows(rows, '(Row 8 HE_PREPARED_SOURCE',
        '      (Row 9 HE_PREPARED_ATTEMPTS "he-prepared-attempts" sequence none identity '
        '"reached original match and guard evidence for bounded closed symbolic and integer arguments")')
    rows = append_rows(rows, '(Row HE_PREPARED_SOURCE PREPARED_SOURCE_UNCOVERED',
        '      (Row HE_PREPARED_ATTEMPTS RESOURCE)\n'
        '      (Row HE_PREPARED_ATTEMPTS PREPARED_SOURCE_UNCOVERED)')
    rows = append_rows(rows, 'HE_PREPARED_SOURCE fast fast true false true false flag',
        '      (Row 9 EVALUATOR_HE_PREPARED_ATTEMPTS "evaluator.he-prepared-attempts" evaluator\n'
        '        "the prepared answer cursor at original matches, prunes and scalar guards"\n'
        '        "independent raw head shape and lexical variables; ordered integer comparison"\n'
        '        "DirectionalMatching and PreparedGuardEvidence; scope and operand controls"\n'
        '        HE_PREPARED_ATTEMPTS fast fast true false true false flag)')
    return append_rows(rows, '(Row 42 HE_PREPARED_SELECTED_SOURCE',
        '      (Row 43 HE_PREPARED_HEAD_IMAGE EVALUATOR_HE_PREPARED_ATTEMPTS "head-image" '
        '"the image of each written variable at a reached successful match")\n'
        '      (Row 44 HE_PREPARED_HEAD_MISS EVALUATOR_HE_PREPARED_ATTEMPTS "head-miss" '
        '"an original attempted match refuses a candidate")\n'
        '      (Row 45 HE_PREPARED_HEAD_PRUNE EVALUATOR_HE_PREPARED_ATTEMPTS "head-prune" '
        '"an original native advance past a head that cannot match")\n'
        '      (Row 46 HE_PREPARED_GUARD_KEEP EVALUATOR_HE_PREPARED_ATTEMPTS "guard-keep" '
        '"both original scalar operands and the branch polarity at an accepted guard")\n'
        '      (Row 47 HE_PREPARED_GUARD_REFUSE EVALUATOR_HE_PREPARED_ATTEMPTS "guard-refuse" '
        '"both original scalar operands and the branch polarity at a rejected guard")\n'
        '      (Row 48 HE_PREPARED_GUARD_DEFER EVALUATOR_HE_PREPARED_ATTEMPTS "guard-defer" '
        '"a scalar guard the cursor leaves to another route; never a negative answer")\n'
        '      (Row 49 HE_PREPARED_HEAD_DEFER EVALUATOR_HE_PREPARED_ATTEMPTS "head-defer" '
        '"a match that did not decide an original head")')


def he_prepared_census_rows(rows):
    rows = append_rows(rows, '(Row 10 HE_PREPARED_DELIVERY',
        '      (Row 11 HE_PREPARED_CENSUS "he-prepared-census" sequence none identity '
        '"reuse of an independent source census, not of evaluation results")')
    rows = append_rows(rows, '(Row HE_PREPARED_DELIVERY PREPARED_SOURCE_UNCOVERED',
        '      (Row HE_PREPARED_CENSUS RESOURCE)\n'
        '      (Row HE_PREPARED_CENSUS PETTA_CHANGED)\n'
        '      (Row HE_PREPARED_CENSUS PREPARED_SOURCE_UNCOVERED)')
    rows = append_rows(rows, 'HE_PREPARED_DELIVERY fast fast true false true false flag',
        '      (Row 11 EVALUATOR_HE_PREPARED_CENSUS "evaluator.he-prepared-census" evaluator\n'
        '        "compiled prepared equation occurrences"\n'
        '        "independent raw census at a live read vector, or a witnessed edit"\n'
        '        "ordered duplicate ranks; physical rebasing is not permission to reuse a verdict"\n'
        '        HE_PREPARED_CENSUS fast fast true false true false flag)')
    return append_rows(rows, '(Row 54 HE_DELIVERY_STOP',
        '      (Row 55 HE_CENSUS_WORD EVALUATOR_HE_PREPARED_CENSUS "word" '
        '"compare the new compiler proposal against an independent ordered word")\n'
        '      (Row 56 HE_CENSUS_HIT EVALUATOR_HE_PREPARED_CENSUS "hit" '
        '"reuse validated at the same live read vector")\n'
        '      (Row 57 HE_CENSUS_BUILT EVALUATOR_HE_PREPARED_CENSUS "built" '
        '"a new raw census was built and validated")\n'
        '      (Row 58 HE_CENSUS_REPAIRED EVALUATOR_HE_PREPARED_CENSUS "repaired" '
        '"a verified raw splice or a committed positional receipt")\n'
        '      (Row 59 HE_CENSUS_FALLBACK EVALUATOR_HE_PREPARED_CENSUS "fallback" '
        '"use the existing independent scan, without a cache verdict")\n'
        '      (Row 60 HE_CENSUS_DECODED EVALUATOR_HE_PREPARED_CENSUS "decoded" '
        '"raw entries independently classified in a census build")\n'
        '      (Row 61 HE_CENSUS_COMPARED EVALUATOR_HE_PREPARED_CENSUS "compared" '
        '"raw entries compared while trying to witness an edit")\n'
        '      (Row 62 HE_CENSUS_APPENDED EVALUATOR_HE_PREPARED_CENSUS "appended" '
        '"an intact raw prefix extended by unselected atoms")\n'
        '      (Row 63 HE_CENSUS_SUFFIX EVALUATOR_HE_PREPARED_CENSUS "suffix" '
        '"new raw entries classified while checking an append")')


def instrument_census_swap(source):
    """Observe the actual tail move and its emitted importer notifications."""
    name = "static __attribute__((nonnull(1))) void space_occurrences_erase_noted("
    if source.count(name) != 1:
        raise ValueError("review ordinary bag publication")
    erase_end = source.index("\n}\n", source.index(name)) + 2
    erase_next_line = source.count("\n", 0, erase_end) + 2
    notify_name = "static __attribute__((noinline, cold)) void space_notify_importers("
    if source.count(notify_name) != 1:
        raise ValueError("review importer publication")
    notify_at = source.index(notify_name)
    notify_end = source.index("\n}\n", notify_at) + 2
    notify_next_line = source.count("\n", 0, notify_end) + 2
    notify = source[notify_at:notify_end]
    notify = insert(notify, "    for (uint32_t i = 0u; i < s->importer_count; i++)\n", """#ifndef CETTA_CHECKED_EXECUTION_OFF
    bool census_tracks = he_prepared_census_tracks_notification(s);
#endif
    for (uint32_t i = 0u; i < s->importer_count; i++)
#ifndef CETTA_CHECKED_EXECUTION_OFF
    {
        SpaceReadToken census_notice = census_tracks ? space_read_token(s->importers[i]) : (SpaceReadToken){0};
#endif
""")
    notify = insert(notify, "            head_clocks_noted);", """            head_clocks_noted);
#ifndef CETTA_CHECKED_EXECUTION_OFF
        if (census_notice.space)
            he_prepared_census_record_notification(census_notice, space_read_token(s->importers[i]));
    }
#endif""")
    interface = """#ifndef CETTA_CHECKED_EXECUTION_OFF
#include "checked.h"
extern bool he_prepared_census_open_linked_swap(Space *);
extern bool he_prepared_census_tracks_notification(const Space *);
extern void he_prepared_census_record_notification(SpaceReadToken, SpaceReadToken);
extern void he_prepared_census_record_swap(Space *, SpaceReadToken, CettaIndex, CettaIndex, AtomId, AtomId, bool);
#endif
"""
    source = source[:notify_at] + interface + notify + f"\n#line {notify_next_line}" + source[notify_end:]
    start = source.index(name)
    end = source.index("\n}\n", start) + 2
    native = source[start:end]
    port = insert(native, "    AtomId removed = CETTA_ATOM_ID_NONE;", """#ifndef CETTA_CHECKED_EXECUTION_OFF
    bool census_observes_swap = CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_CENSUS) &&
        space_plan(s)->laws == SPACE_LAWS_BAG && !space_has_overlay_base(s) &&
        !s->native.start && !space_has_marks(s) && !space_dense_facts(s) && !s->change_observer;
    SpaceReadToken census_before = census_observes_swap ? space_read_token(s) : (SpaceReadToken){0};
    bool census_linked = census_observes_swap && s->importer_count && he_prepared_census_open_linked_swap(s);
#endif
    AtomId removed = CETTA_ATOM_ID_NONE;""")
    port = insert(port, "    if (moved == CETTA_ATOM_ID_NONE)\n        moved = removed;", """#ifndef CETTA_CHECKED_EXECUTION_OFF
    AtomId census_moved = moved;
#endif
    if (moved == CETTA_ATOM_ID_NONE)
        moved = removed;""")
    port = insert(port, "    space_path_indexes_adopt_prefix_epoch(s, followed_prefix);", """    space_path_indexes_adopt_prefix_epoch(s, followed_prefix);
#ifndef CETTA_CHECKED_EXECUTION_OFF
    if (census_observes_swap)
        he_prepared_census_record_swap(s, census_before, raw, moved_from, removed, census_moved, census_linked);
#endif""")
    return source[:start] + port + f"\n#line {erase_next_line}" + source[end:]


def prepared_family_registry(text):
    """Derive the private prepared-family switch when selection changes."""
    state = "uint8_t cetta_check_state[CETTA_CHECK_ROUTE_COUNT];\n"
    text = insert(text, state, state + """#ifndef CETTA_CHECKED_EXECUTION_OFF
extern bool cetta_private_prepared_trace_requested;
bool cetta_private_prepared_family_enabled;
void cetta_private_prepared_family_refresh(void) {
    cetta_private_prepared_family_enabled =
        cetta_private_prepared_trace_requested ||
        CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_SOURCE) ||
        CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_ATTEMPTS) ||
        CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_DELIVERY) ||
        CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_CENSUS);
}
#endif
""")
    published = "    memcpy(cetta_check_state, state, sizeof state);\n"
    return insert(text, published, published + """#ifndef CETTA_CHECKED_EXECUTION_OFF
    cetta_private_prepared_family_refresh();
#endif
""")


def exports(unit):
    rows = subprocess.check_output(
        ["nm", "--defined-only", "--extern-only", "--format=posix", unit],
        text=True).splitlines()
    return {entry[0]: entry[1] for row in rows if (entry := row.split())}


def detached_prepared_names(out, unit, *, attempts=False, deliver=False, census=False):
    """Keep the original object intact; rename one observed build of it."""
    names = exports(unit)
    if not names or any(kind != "T" or not name.startswith("cetta_prepared_pure_")
                        for name, kind in names.items()):
        raise ValueError("review the prepared object interface")
    renames = "\n".join(f"#define {name} observed_{name}" for name in sorted(names)) + "\n"
    (out / "src/prepared-observed-symbols.h").write_text(renames)
    dispatch = """#ifndef CETTA_CHECKED_EXECUTION_OFF
#include "checked.h"
"""
    if census:
        dispatch += """extern bool cetta_private_prepared_family_enabled;
static inline bool private_prepared_source_enabled(void) {
    return __builtin_expect(cetta_private_prepared_family_enabled, 0);
}
"""
    else:
        dispatch += """\
extern bool cetta_private_prepared_trace_requested;
static inline bool private_prepared_source_enabled(void) {
    return CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_SOURCE) ||
"""
        if attempts:
            dispatch += "        CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_ATTEMPTS) ||\n"
        if deliver:
            dispatch += "        CETTA_CHECK_ACTIVE(CETTA_CHECK_EVALUATOR_HE_PREPARED_DELIVERY) ||\n"
        dispatch += "        __builtin_expect(cetta_private_prepared_trace_requested, 0);\n}\n"
    dispatch += "".join(f"extern __typeof__({name}) observed_{name};\n" for name in sorted(names))
    dispatch += "".join(f"#define {name} (private_prepared_source_enabled() ? "
                        f"observed_{name} : {name})\n" for name in sorted(names))
    dispatch += "#endif\n"
    return names, dispatch


def symbolic_solver_core(source):
    """Take only the independent graph and solver, without evaluator ports."""
    declarations = source[source.index("enum { PEO_NODES"):source.index("static bool peo_fault(")]
    graph = source[source.index("static bool peo_tick("):source.index("/* These are reads of the actual binding world")]
    solver = source[source.index("static PeoTerm peo_deref("):
                    source.index("#ifdef PEO_CHECK_DIRECTIONAL\n/* Caller terms")]
    return declarations + graph + solver


def stage_runtime(provider, frozen, build, image):
    """Keep the build's private registry lib/ out of executable lookup."""
    provider, frozen, build = (path.resolve(strict=True) for path in (provider, frozen, build))
    image = image.resolve()
    if image.exists() or any(image.is_relative_to(path) or path.is_relative_to(image)
                             for path in (provider, frozen)):
        raise ValueError("the runtime image must be new and private")
    pins = manifest(build)
    match(frozen / "inputs.sha256", pins["frozen-manifest"])
    match(frozen / "control", pins["stock-control"])
    match(build / "checked", pins["checked"])
    match(build / "alias-origin.so", pins["alias-origin.so"])
    for role, exe, pin in (("reference", frozen / "control", pins["stock-control"]),
                           ("candidate", build / "checked", pins["checked"])):
        root = image / role
        root.mkdir(parents=True)
        shutil.copy2(exe, root / "cetta")
        match(root / "cetta", pin)
        for name in ("lib", "langdef"):
            directory = (provider / name).resolve(strict=True)
            if not directory.is_dir():
                raise ValueError(f"{name} is not a directory")
            (root / name).symlink_to(directory, target_is_directory=True)
    sidecar = image / "candidate/alias-origin.so"
    shutil.copyfile(build / "alias-origin.so", sidecar)
    match(sidecar, pins["alias-origin.so"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("provider", type=Path)
    p.add_argument("frozen", type=Path)
    p.add_argument("petta", type=Path, help="qualified compact PeTTa build with typed entries")
    p.add_argument("ordinary", type=Path, help="qualified ordinary PeTTa build with the alias sidecar")
    p.add_argument("output", type=Path)
    p.add_argument("--admitted", action="store_true", help="also check the mixed HE rule lease")
    p.add_argument("--rigid-petta", action="store_true",
                   help="also check the directional attempts in the retained PeTTa route")
    p.add_argument("--both-open", action="store_true",
                   help="also check HE's two-sided symbolic openings")
    p.add_argument("--prepared-source", action="store_true",
                   help="also check original prepared HE source occurrences")
    p.add_argument("--prepared-attempts", action="store_true",
                   help="also check the original prepared HE match and scalar guard decisions")
    p.add_argument("--prepared-delivery", action="store_true",
                   help="also check actual prepared HE lease, acceptance and stop")
    p.add_argument("--prepared-census", action="store_true",
                   help="also test checked reuse and repair of the prepared source census")
    p.add_argument("--prepared-census-swaps", action="store_true",
                   help="also deliver real HE bag removals to the private census")
    a = p.parse_args()
    if a.rigid_petta and not a.admitted:
        p.error("--rigid-petta reuses the native frame observation built with --admitted")
    if a.both_open and not (a.rigid_petta and a.admitted):
        p.error("--both-open extends the qualified combined admitted and directional build")
    if a.prepared_source and not a.both_open:
        p.error("--prepared-source extends the combined build with --both-open")
    if a.prepared_attempts and not a.prepared_source:
        p.error("--prepared-attempts also requires --prepared-source")
    if a.prepared_delivery and not a.prepared_attempts:
        p.error("--prepared-delivery extends the full prepared observation")
    if a.prepared_census and not a.prepared_delivery:
        p.error("--prepared-census extends the qualified delivery build")
    if a.prepared_census_swaps and not a.prepared_census:
        p.error("--prepared-census-swaps requires --prepared-census")
    provider, frozen, petta, ordinary = (part.resolve(strict=True) for part in
                                         (a.provider, a.frozen, a.petta, a.ordinary))
    out = a.output.resolve()
    if out.exists() or any(out.is_relative_to(x) or x.is_relative_to(out)
                           for x in (provider, frozen, petta, ordinary)):
        p.error("output must be a new private directory separate from all inputs")
    if any(x.is_relative_to(provider) for x in (frozen, petta, ordinary)):
        p.error("inputs must not be built inside the provider")

    input_pins, compact_pins, ordinary_pins = map(manifest, (frozen, petta, ordinary))
    input_manifest = digest(frozen / "inputs.sha256")
    for pins in (compact_pins, ordinary_pins):
        if pins["frozen-manifest"] != input_manifest:
            p.error("the PeTTa observers were not built on these frozen inputs")
    match(frozen / "control", input_pins["control"])
    match(provider / "src/space.c", PIN)
    match(petta / "src/selector.c", compact_pins.get("src/selector.c"))
    match(petta / "src/open.c", compact_pins["src/open.c"])
    match(provider / "src/open_equation_machine.h", compact_pins["provider-open-equation-header"])
    baseline = (provider / REGISTRY[0]).read_text()
    match(petta / REGISTRY[0], compact_pins[REGISTRY[0]])
    match(petta / REGISTRY[4], compact_pins[REGISTRY[4]])
    if (petta / REGISTRY[0]).read_text() != combined_registry(baseline):
        p.error("the PeTTa observers used different registry rows")
    provider_names = (*REGISTRY, "src/open_equation_machine.h", "src/space.h",
                      *("src/" + f for f in REPAIR))
    if a.admitted:
        match(provider / "src/eval.c", EVAL_PIN)
        provider_names += ("src/eval.c",)
    if a.rigid_petta:
        match(provider / "src/petta_search_machine.c", SEARCH_PIN)
        provider_names += ("src/petta_search_machine.c",)
    if a.prepared_source:
        match(provider / "src/prepared_pure_machine.c", PREPARED_PIN)
        provider_names += ("src/prepared_pure_machine.c", "src/prepared_pure_machine.h")
    if a.prepared_delivery:
        match(provider / "src/owned_execution.c", delivery.OWNED_PIN)
        match(provider / "src/eval_owned_execution.inc", delivery.ADAPTER_PIN)
        provider_names += ("src/owned_execution.c", "src/owned_execution.h",
                           "src/eval_owned_execution.inc", "src/call_outcome_record.h")
    provider_pins = {name: digest(provider / name) for name in provider_names}

    def make(*args, capture=False):
        cmd = ["make", "--no-print-directory", "-s", "-f", "Makefile",
               "-f", str(HERE / "petta-application-origin.mk"),
               "-f", str(HERE / "checked-equation-application.mk"),
               f"FROZEN={frozen}", f"OUTPUT={out}", "COMPACT_REUSE_ORDINARY=1",
               "PEO_ALIAS_PROVIDER=dynamic", f"HE_ADMITTED={int(a.admitted)}",
               f"HE_PREPARED_CHECK={int(a.prepared_source)}",
               f"HE_PREPARED_ATTEMPTS={int(a.prepared_attempts)}",
               f"HE_PREPARED_DELIVERY={int(a.prepared_delivery)}",
               f"HE_PREPARED_CENSUS={int(a.prepared_census)}", *args]
        if capture:
            return subprocess.check_output(cmd, cwd=provider, text=True)
        subprocess.run(cmd, cwd=provider, check=True)
        return None

    names = make("application-objects", capture=True).splitlines()
    if not names or any(Path(n).is_absolute() or ".." in Path(n).parts for n in names):
        p.error("unexpected frozen link configuration")
    for name in names:
        match(frozen / "inputs" / name, input_pins.get(name))
    cesta = (provider / make("petta-checked-tool", capture=True).strip()).resolve(strict=True)

    (out / "lib").mkdir(parents=True)
    (out / "src/generated").mkdir(parents=True)
    repaired = out / "repaired"
    (repaired / "src").mkdir(parents=True)
    for name in REPAIR:
        shutil.copyfile(provider / "src" / name, repaired / "src" / name)
    for name, pin in PATCHES:
        patch = HERE / name
        match(patch, pin)
        subprocess.run(["patch", "--batch", "--forward", "--fuzz=0", "-p1", "-i", patch],
                       cwd=repaired, check=True)
    shutil.copyfile(repaired / "src/space_alias.h", out / "src/space_alias.h")
    # space.h includes space_alias.h through a quoted include. Enter the
    # copied pair together so another provider header cannot win that include.
    shutil.copyfile(provider / "src/space.h", out / "src/space.h")

    def take(name, donor, pins):
        match(donor / name, pins.get(name))
        shutil.copyfile(donor / name, out / name)
        match(out / name, pins[name])

    for name in (*OBJECTS, "src/observed.c", *("src/" + n for n in PE_INCLUDES[:4])):
        take(name, petta, compact_pins)
    for name in ("alias-origin.o", "alias-origin.so", "fault-alias-origin.o", "fault-alias-origin.so",
                 *("src/" + n for n in PE_INCLUDES[4:])):
        take(name, ordinary, ordinary_pins)
    def all_routes(base):
        rows = render(base)
        if a.admitted:
            rows = points(rows)
        if a.rigid_petta:
            rows = petta_rigid_points(rows)
        if a.both_open:
            rows = he_open_points(rows)
        if a.prepared_source:
            rows = he_prepared_source_rows(rows)
        if a.prepared_attempts:
            rows = he_prepared_attempt_rows(rows)
        if a.prepared_delivery:
            rows = delivery.rows(rows)
        return he_prepared_census_rows(rows) if a.prepared_census else rows

    build_registry(provider, out, cesta, render=all_routes)
    append_only((petta / REGISTRY[4]).read_text(), (out / REGISTRY[4]).read_text())
    if a.prepared_census:
        checked_registry = out / "src/checked.c"
        checked_registry.write_text(prepared_family_registry(checked_registry.read_text()))

    if a.prepared_source:
        units = [part for part in names if part.startswith("src/prepared_pure_machine.") and
                 part.endswith(".o")]
        if len(units) != 1:
            p.error("the primary runtime must have exactly one frozen prepared machine object")
        prepared_names, prepared_dispatch = detached_prepared_names(
            out,frozen / "inputs" / units[0],attempts=a.prepared_attempts,deliver=a.prepared_delivery,
            census=a.prepared_census)
    if a.prepared_delivery:
        units = [part for part in names if part.startswith("src/owned_execution.") and
                 part.endswith(".o")]
        if len(units) != 1:
            p.error("the primary runtime must have exactly one frozen owned-execution object")
        delivery_names = exports(frozen / "inputs" / units[0])
        if not delivery_names or any(kind != "T" or not name.startswith("cetta_")
                                     for name, kind in delivery_names.items()):
            p.error("review the owned-execution interface")
        renames = "".join(f"#define {name} he_delivery_{name}\n" for name in sorted(delivery_names))
        for item in ("he-prepared-delivery-port.h", "he-prepared-delivery-owner.inc"):
            shutil.copyfile(HERE / item, out / "src" / item)
        (out / "src/owned-delivery.c").write_text(
            delivery.owned((provider / "src/owned_execution.c").read_text(), renames))

    space = instrument_entry((repaired / "src/space.c").read_text())
    if a.prepared_census_swaps:
        space = instrument_census_swap(space)
    if a.admitted:
        space = space_ports(space)
        for name in ("he-admitted-check.h", "he-admitted-check.inc", "observed-rule-visit.h"):
            shutil.copyfile(HERE / name, out / "src" / name)
        evaluator = out / "evaluator"
        (evaluator / "generated").mkdir(parents=True)
        for name in ("checked.h", "generated/checked_routes.generated.h", "he-admitted-check.h",
                     "observed-rule-visit.h"):
            shutil.copyfile(out / "src" / name, evaluator / name)
        original_eval = (provider / "src/eval.c").read_text()
        eval_text = eval_port(original_eval)
        if a.prepared_source:
            place = '#include "space_match_scan.h"\n'
            after = original_eval.index(place) + len(place)
            line = original_eval.count("\n", 0, after) + 1
            if a.prepared_delivery:
                prepared_dispatch += delivery.DISPATCH
            eval_text = insert(eval_text, place, place + prepared_dispatch + f'#line {line} "src/eval.c"\n')
        if a.prepared_delivery:
            shutil.copyfile(out / "src/he-prepared-delivery-port.h",
                            evaluator / "he-prepared-delivery-port.h")
            (evaluator / "eval_owned_execution.inc").write_text(
                delivery.adapter((provider / "src/eval_owned_execution.inc").read_text()))
            eval_text = delivery.evaluator(eval_text, original_eval)
        (evaluator / "eval.c").write_text(eval_text)
    (out / "src/space-landings.c").write_text(retained_space(space))
    program = retained_program((repaired / "src/petta_program.c").read_text())
    if a.rigid_petta:
        original_search = (provider / "src/petta_search_machine.c").read_text()
        if compact_search(retained_search(original_search)) != (out / "src/observed.c").read_text():
            p.error("the ordinary generator cannot reproduce the pinned PeTTa donor")
        (out / "src/observed.c").write_text(compact_search(retained_search(original_search, rigid=True)))
        for name in (PE_INCLUDES[0], PE_INCLUDES[1], PE_INCLUDES[4]):
            shutil.copyfile(HERE / name, out / "src" / name)
        program = "#define PEO_CHECK_DIRECTIONAL 1\n" + program
    (out / "src/program.c").write_text(program)
    (out / "src/alias.c").write_text(retained_alias((repaired / "src/space_alias.c").read_text()))
    he = (HERE / "he-equation-checked-read.inc").read_text()
    he = insert(he, "CETTA_CHECK_CAUSE_UNSUPPORTED_SHAPE", "CETTA_CHECK_CAUSE_PETTA_ORDINARY_SHAPE")
    he = insert(he, "CETTA_CHECK_CAUSE_CHANGED_READ", "CETTA_CHECK_CAUSE_PETTA_CHANGED")
    if a.both_open:
        he = "#define HE_CHECK_BOTH_OPEN 1\n" + he
        shutil.copyfile(HERE / "he-open-binding-word.inc", out / "src/he-open-binding-word.inc")
        (out / "src/symbolic-observer-solver.inc").write_text(symbolic_solver_core(
            (out / "src/petta-ordinary-symbolic-opening.inc").read_text()))
    (out / "src/he-equation-checked-read.inc").write_text(he)
    if a.prepared_source:
        if a.prepared_census:
            shutil.copyfile(HERE / "he-prepared-census.inc", out / "src/he-prepared-census.inc")
        if a.prepared_attempts:
            shutil.copyfile(HERE / "he-prepared-attempt-reference.inc",
                            out / "src/he-prepared-attempt-reference.inc")
        prepared_text = instrument_trails(
            (provider / "src/prepared_pure_machine.c").read_text(),
            registry=True,attempts=a.prepared_attempts,census=a.prepared_census)
        (out / "src/prepared.c").write_text(
            delivery.producer(prepared_text) if a.prepared_delivery else prepared_text)
    make("equation-application-check",
         *(("he-admitted-link-controls",) if a.admitted else ()),
         *(("petta-compact-check-out",) if a.rigid_petta else ()),
         *(("he-both-open-link-controls",) if a.both_open else ()),
         *(("he-prepared-attempt-native",) if a.prepared_attempts else ()),
         *(("he-prepared-delivery-native",) if a.prepared_delivery else ()),
         *(("he-prepared-census-native",) if a.prepared_census else ()))
    if a.prepared_source:
        expected = {f"observed_{name}": kind for name, kind in prepared_names.items()}
        expected["cetta_private_prepared_trace_requested"] = "B"
        if exports(out / "prepared.o") != expected:
            raise ValueError("prepared diagnostic does not have the same scoped interface")
        if a.prepared_attempts and exports(out / "prepared-fault.o") != expected:
            raise ValueError("prepared mutation control changed the scoped interface")
    if a.prepared_delivery:
        expected = {f"he_delivery_{name}": kind for name, kind in delivery_names.items()}
        expected.update(he_prepared_delivery_bind="T", he_prepared_delivery_issue="T")
        if any(exports(out / part) != expected
               for part in ("owned-delivery.o", "owned-delivery-fault.o")):
            raise ValueError("delivery observer changed the scoped interface")
    for name, pin in provider_pins.items():
        match(provider / name, pin)
    for name in names:
        match(frozen / "inputs" / name, input_pins[name])
    tested = sorted(path.relative_to(out) for path in out.rglob("*") if path.is_file())
    with (out / "inputs.sha256").open("w") as ledger:
        for path in tested:
            ledger.write(f"{digest(out / path)}  {path}\n")
        for name in ("stock-control", "guest-control"):
            ledger.write(f"{input_pins['control']}  {name}\n")
        ledger.write(f"{input_manifest}  frozen-manifest\n")
        ledger.write(f"{digest(petta / 'inputs.sha256')}  compact-manifest\n")
        ledger.write(f"{digest(ordinary / 'inputs.sha256')}  ordinary-manifest\n")
    stage_runtime(provider, frozen, out, out / "image")
    print("Combined equation check:", digest(out / "checked"))


if __name__ == "__main__":
    main()
