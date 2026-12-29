#!/usr/bin/env python3
"""Compare the compiled contextual reader and the native compiler, by application.

Run lake build gsltReadCoverage first. Specify the CeTTa checkout with
--cetta and the directory containing module/ and examples/ with --gslt-source.
Use the same --library directories as check_transform_corpus.py. By default
this also checks the companion examples and each corrected refusal control.
A report is diagnostic. A refused installation has no converse theorem.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import NamedTuple
from gslt_negative_selectors import EQUATION_SORT, NO_SOURCE

PACKAGE = Path(__file__).resolve().parents[1]

# The direct fixtures exercise a designated entry. Some of them also
# expose the same malformed rule through its closed theory selector.
REFUSAL_SELECTORS = {
    "control/refused_sort_mismatch": "BadSort",
    "gslt/AllOk": "AllOk", "gslt/Chains": "Chains",
    "gslt/refused_collection_equation": "Choice",
    "gslt/refused_collection_rewrite": "Choice",
    "gslt/refused_declared_binding": "Shadowed",
    "gslt/refused_equation_untyped": "Untyped",
    "gslt/refused_ill_sorted": "IllSorted",
    "gslt/refused_import": "Importing",
    "gslt/refused_inductives": "Data",
    "gslt/refused_inductive_shadowing": "Data",
    "gslt/refused_rest_of_result": "Lose",
    "gslt/refused_rewrite_binder_scope": "Scope",
    "gslt/refused_rewrite_binder_sort": "Scope",
    "gslt/refused_two_instances": "Calc",
    "gslt/refused_unsorted_variable": "Unsorted",
}

# Negative selectors embedded in otherwise valid modules. A parse
# failure cannot take the place of a checked declaration refusal.
WRONG_SORT = "a judgment argument has the wrong sort"
COLLISION = "a join of declarations that collide"
MIXED_SORTS = "incompatible sorts"
PHASES = {COLLISION: "reader", MIXED_SORTS: "presentation"}
TRANSITIONS = "fixtures/modules/ordered/IndexedTransitions.module"
DELAY = '((definition "Delay" ("t") "^x.t"))'

NAMED_REFUSALS = {
    ("fixtures/freshness_scopes.module", "Contradiction"):
        "a local freshness subject contains the name required to be absent",
    ("fixtures/freshness_scopes.module", "LostName"):
        "a binder argument disagrees with a local freshness condition",
    ("fixtures/rule_origins.module", "Ambiguous"): COLLISION,
    ("fixtures/indexed_traversal.module", "Independent"): COLLISION,
    ("fixtures/indexed_folds.module", "WrongIndex"): EQUATION_SORT,
    ("fixtures/judgment_telescopes.module", "WrongIndex"): WRONG_SORT,
    ("fixtures/judgment_telescopes.module", "CrossedSorts"): MIXED_SORTS,
    ("fixtures/local_premises.module", "Escape"): NO_SOURCE,
    (TRANSITIONS, "DependsOnMember"):
        "no grouped formation was found with a homogeneous domain and a result independent of the block",
    (TRANSITIONS, "MixedFields"): NO_SOURCE,
    (TRANSITIONS, "ExtraField"): NO_SOURCE,
    (TRANSITIONS, "NestedInstead"): NO_SOURCE,
    ("examples/DependentCollections.module", "BadBool"): WRONG_SORT,
    ("examples/DependentCollections.module", "BadHetero"): WRONG_SORT,
    ("examples/IndexedRoutes.module", "Bad"): WRONG_SORT,
}


def files(source, runtime, repairs, extra):
    for key, directory in (("module", source / "module"), ("fixtures", runtime / "tests/tcalc"),
                           ("examples", source / "examples"), ("runtime", runtime / "examples")):
        for path in sorted(directory.rglob("*.module")):
            yield f"{key}/{path.relative_to(directory)}", path
    for key, path in repairs.items():
        yield f"repairs/{key}.module", path
    for i, folder in enumerate(extra):
        if folder.is_file():
            yield f"extra-{i}/{folder.name}", folder
        else:
            for path in sorted(folder.rglob("*.module")):
                yield f"extra-{i}/{path.relative_to(folder)}", path


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, default=PACKAGE / ".lake/build/bin/gsltReadCoverage")
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--cetta-root", type=Path,
                        help="checkout supplying the grammar and libraries for a separate binary")
    parser.add_argument("--gslt-source", type=Path, required=True)
    parser.add_argument("--library", action="append", default=[], type=Path)
    parser.add_argument("--extra", action="append", default=[], type=Path)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--contexts", type=Path, help="check formal applications alongside an existing readings.tsv")
    parser.add_argument("--strict-ledger", type=Path, help="check the native coverage.tsv selectors individually")
    parser.add_argument("--guided", action="store_true", help="reconstruct and validate the native reading in Lean")
    parser.add_argument("--earlier", type=Path, help="report how the readings differ from an earlier readings.tsv")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--timeout", type=float)
    parser.add_argument("--only", help="select files by regular expression")
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error("--jobs must be positive")
    for key in ("checker", "cetta", "gslt_source"):
        setattr(options, key, getattr(options, key).resolve(strict=True))
    for key in ("library", "extra"):
        setattr(options, key, [d.resolve(strict=True) for d in getattr(options, key)])
    options.work = options.work.resolve()
    options.work.mkdir(exist_ok=True, parents=True)
    return options


def inputs(options, runtime, corpus, folder, patterns):
    """Reuse the native suite's fixes, without changing its test modules."""
    from check_refusal_repairs import repair_selectors
    repairs = {}
    if patterns.keys() != corpus.REFUSALS.keys():
        raise ValueError("the corrected controls and refusal cases differ")
    (folder / "Missing.module").write_text(
        "Module Missing { Theory Supplied() { Types { Data; } } theory Supplied() }\n")
    for key, edits in patterns.items():
        text = (runtime / f"tests/tcalc/modules/{key}.module").read_text()
        for old, new in edits:
            if old not in text:
                raise ValueError(f"{key} lacks the text of its correction")
            text = text.replace(old, new)
        path = folder / (Path(key).name + ".module")
        path.write_text(text)
        repairs[key] = path

    for key, file in files(options.gslt_source, runtime, repairs, options.extra):
        if options.only and not re.search(options.only, key):
            continue
        yield key, file, file, None, "()"
        if key == "fixtures/indexed_folds.module":
            yield key, file, file, "VectorTree", corpus.APPLY
            yield key, file, file, "WrongIndex", corpus.APPLY
            yield key, file, file, "Notation", DELAY
        if key == "examples/IndexedTabulate.module":
            closure = options.gslt_source / "examples/IndexedTabulateApplication.module"
            yield key, file, closure, "NaturalTables", "()"
        # The corpus also checks parameterized fragments at a supplied application.
        picks = [""] + ([corpus.TYPED_ENTRIES[key][0]] if key in corpus.TYPED_ENTRIES else [])
        if key == "module/MeTTaToMegalodon.module":
            picks.append("ComposeOver")
        for selector in picks:
            app, target, notation = corpus.entry_point(options.gslt_source, key, file, selector)
            if (app, target, notation) != (file, selector, "()"):
                yield key, file, app, target, notation
    for stem, file, selectors in repair_selectors(runtime / "tests/tcalc", folder):
        key = f"repairs/{stem}.module"
        if not options.only or re.search(options.only, key):
            yield key, file, file, selectors, "()"


def text(command, timeout, env=None):
    run = subprocess.run(command, timeout=timeout, text=True, capture_output=True, env=env)
    if run.returncode:
        raise ValueError(f"exit {run.returncode}: {(run.stderr or run.stdout)[-500:]}")
    return run.stdout.splitlines()


def run_file(options, runtime, corpus, tmp, key, file, app, target, notation):
    roots = [file.parent, options.gslt_source / "module", options.gslt_source / "examples",
             *options.library]
    libs = [arg for path in roots for arg in ("--library", path)]
    env = dict(os.environ, CETTA_ROOT=str(runtime), CETTA_BIN=str(options.cetta))
    mode = ["--guided"] if options.guided else []
    if notation != "()":
        mode.extend(["--notation", notation])
    lines = text([options.checker, *mode, *libs, app], options.timeout, env)
    readings = [json.loads(line) for line in lines]
    if isinstance(target, set):
        readings = [r for r in readings if r["selector"] in target]
        if {r["selector"] for r in readings} != target:
            raise ValueError(f"{app.name}: a generated application disappeared")
    elif target is not None:
        readings = [r for r in readings if r["selector"] == target]
    if not readings:
        raise ValueError(f"no record for {app.name} {target or 'entry'}")
    driver = tmp / "selectors.metta"
    library = corpus.directories(roots)
    commands = []
    typed = corpus.TYPED_ENTRIES.get(key)
    for i, row in enumerate(readings):
        inputs = typed.inputs if typed and row["selector"] == typed.theory else "()"
        src = corpus.compiler_input(app, row["selector"] or "", library, notation, inputs, tmp / f"{i}.tcalc")
        steps = src.splitlines()
        commands.extend(steps if not commands else steps[2:])
    driver.write_text("\n".join(commands) + "\n")
    native = text([options.cetta, driver], options.timeout)
    if native[:2] != ["true", "true"] or len(native) != len(readings) + 2:
        raise ValueError("unrecognized native output " + repr(native[:3])[:320])
    for i, (row, output) in enumerate(zip(readings, native[2:], strict=True)):
        row["file"] = key
        row["application"] = app.name if target is not None else ""
        row["notation"] = notation
        row["native"] = "compiled" if output.startswith("(compiled ") else "refused"
        row["message"] = output[:500]
        row["status"] = classify(row, corpus)
        if row["status"] == "open-interface":
            # These programs are declarations. An unexpected extra
            # executable rule, an omitted index or a changed binder fails.
            actual = (tmp / f"{i}.tcalc").read_text().splitlines()
            if not interface_agrees(app, options.gslt_source, row, actual):
                row["status"] = "signature-disagreement"
                row["detail"] = repr(actual)
        yield row


AT_DECLARATION = {
    ("fixtures/indexed_folds.module", "WrongIndex"): "WrongAllFoldBody",
    ("fixtures/local_premises.module", "Escape"): "Invalid",
    (TRANSITIONS, "MixedFields"): "WrongDomain",
    (TRANSITIONS, "ExtraField"): "TooWide",
    (TRANSITIONS, "NestedInstead"): "NotABlock",
}


def classify(row, corpus):
    from gslt_negative_selectors import controls
    selector = row["selector"]
    ok = row["result"] in {"installed", "interface"}
    native = row["native"] == "compiled"
    path = row["file"]
    if not native and not row["message"].startswith(("(reader ", "(presentation ", "(lowering ")):
        return "native-error"
    case = path, selector
    why = controls(corpus.FIXTURES).get(case)
    if why:
        if ok:
            return "accepted-invalid"
        if row["result"] != "refused" or not row["detail"]:
            return "input-error"
        if not any(row["message"].startswith(f'({stage} (gslt:refused "{why}" ')
                   for stage in ("reader", "presentation", "lowering")):
            return "bad-control"
        return "both-refused"
    if not path.startswith("fixtures/modules/"):
        expected = corpus.refusal_at(path, selector or "")
        if expected:
            if ok:
                return "accepted-invalid"
            if row["message"] != expected[1]:
                return "bad-control"
            return "both-refused" if row["result"] == "refused" else "input-error"
    reason = NAMED_REFUSALS.get((path, selector))
    if reason:
        if ok:
            return "accepted-invalid"
        phase = PHASES.get(reason, "lowering")
        if case in AT_DECLARATION and row["message"] != f'({phase} (gslt:refused "{reason}" "{AT_DECLARATION[case]}"))':
            return "bad-control"
        if not row["message"].startswith(f'({phase} (gslt:refused "{reason}" '):
            return "bad-control"
        return "both-refused" if row["result"] == "refused" else "input-error"
    if path.startswith("fixtures/modules/"):
        key = path[len("fixtures/modules/"):-len(".module")]
        expected = corpus.REFUSALS.get(key) if selector in (None, REFUSAL_SELECTORS.get(key)) else None
        if expected:
            phase, reason, detail = expected
            if ok:
                return "accepted-invalid"
            if row["message"] != f'({phase} (gslt:refused "{reason}" {detail}))':
                return "bad-control"
            if row["result"] == "refused" or (reason.startswith("an import") and
                                                "Missing.module" in row["detail"]):
                return "both-refused"
            return "input-error"
    if row["result"] in {"input", "parse", "disagreement"}:
        return "input-error"
    if row["parameters"] and not ok and not native:
        return "needs-arguments"
    if native:
        if row["result"] == "interface":
            return "open-interface" if row["obligations"] else "signature-disagreement"
        return "checked" if ok else "lean-gap"
    if ok:
        return "native-gap"
    if "a module with several theories and no entry" in row["message"]:
        return "needs-selector"
    return "review-refusal"


class Supply(NamedTuple):
    application: str
    theory: str
    notation: str
    diagnostic: str
    lean: str
    requirement: str
    rules: tuple[str, ...]


def supply_cases(corpus):
    """The unsupplied requests, independent of how the current readers answer."""
    cases = {}

    def add(source, names, supply):
        for name in names:
            key = source, name
            if key in cases:
                raise ValueError(f"duplicate supply requirement {key}")
            cases[key] = supply

    def missing(rule):
        return f'(lowering (gslt:refused "{NO_SOURCE}" "{rule}"))'

    for name, missing_name, step in (("Typing", "stays", "SteppedStays"), ("Computation", "way", "AtData")):
        add("module/LeanComputation.module", [name],
            Supply("", "Kernel", "()",
                   f'(lowering (gslt:refused "an inference calls an undeclared judgment" "{missing_name}"))',
                   f"no formed reading for {step}",
                   "The complete kernel supplies the later judgment and both parts of the definition.",
                   ("SteppedStays", "AtData", "WayCompared")))

    folds = ("FoldSolved", "FoldBranch")
    base = "Answers expects an instance of [Traversal, Universe] at base"
    indexed = (f"{base} (joined reading: {base}) "
               "(application: inductive declarations require the indexed admission route)")
    add("fixtures/indexed_folds.module", ["", "Search"],
        Supply("indexed_folds.module", "Search", corpus.APPLY, missing("FoldSolved"), indexed,
               "Apply interprets the leaf at FoldSolved and the node at FoldBranch.", folds))
    add("fixtures/indexed_folds.module", ["VectorTree"],
        Supply("indexed_folds.module", "VectorTree", corpus.APPLY, missing("FoldSolved"), indexed,
               "Apply for FoldSolved and the three-argument Apply3 for FoldBranch.", folds))
    add("fixtures/indexed_folds.module", ["Notation"],
        Supply("indexed_folds.module", "Notation", DELAY, missing("KeepOuter"), UNFORMED,
               "Delay introduces a fresh binder while preserving the outer variable.", ("KeepOuter",)))
    for source in ("module/IndexedNatVecAppend.module", "fixtures/modules/gslt/IndexedNatVecAppend.module"):
        add(source, ["", "Data"],
            Supply("indexed_append.module", "Converted", "()", missing("AddZero"), UNFORMED,
                   "NatVectors declares Add and Append, including the sum in the result index.",
                   ("AddZero", "AddSucc", "AppendNil", "AppendCons", "LengthZero", "LengthSucc")))

    changed = "a declaration changed its dependent field types, binder roles or result"
    add("module/IndexedSearchTreeFold.module", ["", "Data"],
        Supply("indexed_folds.module", "Search", corpus.APPLY,
               '(presentation (gslt:refused "unknown constructor in a scheme" ((lbl term "branch") "List")))',
               changed, "ListsOver supplies List for branch. SearchTrees supplies Fold. Search adds MapFold and uses Apply.",
               (*folds, "MapFoldBody")))
    add("module/IndexedVectorTreeFold.module", ["", "Data"],
        Supply("indexed_folds.module", "VectorTree", corpus.APPLY,
               '(presentation (gslt:refused "unknown sort in a scheme" ((lbl term "solved") "Answer")))',
               changed, "Answers supplies Answer for solved. VectorsOver and VectorTrees supply Vector and Fold. "
               "VectorTree adds AllFold and uses Apply and Apply3.", (*folds, "AllFoldBody")))
    add("examples/IndexedTabulate.module", ["", "Data"],
        Supply("IndexedTabulateApplication.module", "NaturalTables", "()",
               '(presentation (gslt:refused "unknown sort in a scheme" ((lbl term "Fin") "Nat")))',
               changed, "Supply provides Nat for Fin and Vec for Tabulate. Constant applies Tabulate.", ("Constant",)))
    return cases


# CheckSourceFormation checks the three receiving signatures and rejects
# the changed result index of WrongVectors at the same application.
INTERFACE_FILE = "examples/IndexedOperationInterfaces.module"
INTERFACES = {"NatVectors": ("Add", "Append"), "SearchTrees": ("Fold",),
              "VectorTrees": ("Fold",), "WrongVectors": ("Add", "Append")}


def interface_agrees(source, root, row, actual):
    """Each declaration belongs to a separately checked application."""
    if source.resolve() != (root / INTERFACE_FILE).resolve() or row["rules"]:
        return False
    heads = []
    for line in row["obligations"]:
        match = re.match(r'^\(telescope "([^"]+)" ', line)
        if not match:
            return False
        heads.append(match[1])
    expected = ["(step one)", "(native-binder lam)", *row["obligations"], "(object-signature)"]
    return INTERFACES.get(row["selector"]) == tuple(heads) and expected == actual


def expected_requests(rows, status, cases, only):
    """Pin each request once even if both readers start accepting an incomplete fragment."""
    expected = Counter((source, "", name, "()") for source, name in cases
                       if not only or re.search(only, source))
    observed = Counter((r["file"], r["application"], r["selector"], r["notation"])
                       for r in rows if r["status"] == status)
    if observed != expected:
        print(f"Changed {status} requests", dict(expected - observed), dict(observed - expected), file=sys.stderr)
        return False
    return True


def verify_applications(options, corpus):
    """Require the actual unsupplied failure and the installed rules at the receiving application."""
    with (options.work / "readings.tsv").open() as tab:
        rows = list(csv.DictReader(tab, delimiter="\t"))
    supplies = supply_cases(corpus)
    reviewed = expected_requests(rows, "review-refusal", supplies, options.only)
    interfaces = expected_requests(rows, "open-interface",
                                   [(INTERFACE_FILE, name) for name in INTERFACES], options.only)
    missing = set()
    if not options.only:
        from gslt_negative_selectors import controls
        negative = set(controls(corpus.FIXTURES)) | NAMED_REFUSALS.keys()
        observed = {(row["file"], row["selector"]) for row in rows
                    if not row["application"] and row["status"] == "both-refused"}
        missing = negative - observed
        if missing:
            print("Missing declaration refusals", sorted(missing), file=sys.stderr)
    installed = {(r["file"], r["application"], r["selector"], r["notation"]): Counter(json.loads(r["rules"]))
                 for r in rows if r["status"] == "checked" and r["result"] == "installed"}
    matched = 0
    required = sum(not options.only or bool(re.search(options.only, file)) for file, _ in supplies)
    with (options.work / "applications.tsv").open("w") as out:
        report = csv.writer(out, delimiter="\t", lineterminator="\n")
        report.writerow(["file", "selector", "required_at", "application", "theory", "notation", "status",
                         "requirement", "verified_rules"])
        for row in rows:
            if row["status"] != "review-refusal":
                continue
            pair = supplies.get((row["file"], row["selector"]))
            if pair is None:
                report.writerow([row["file"], row["selector"], row["message"], "", "", "", "unexplained", "", ""])
                continue
            key = row["file"], pair.application, pair.theory, pair.notation
            found = installed.get(key, Counter())
            reason = (row["message"] == pair.diagnostic and row["result"] == "refused"
                      and row["detail"] == pair.lean)
            checked = reason and all(found[s] == count for s, count in Counter(pair.rules).items())
            report.writerow([row["file"], row["selector"], row["message"], *key[1:],
                             "checked-with-supply" if checked else "unverified",
                             pair.requirement, ", ".join(s for s in pair.rules if found[s])])
            matched += checked
    print(f"Supplied readings {matched}/{required}")
    return reviewed and interfaces and not missing and matched == required


# Pin the stage at which each independent reader stops. For the cases
# with a general failure message, CheckSourceFormation
# additionally inspects the actual binding, sort or telescope in Lean.
UNFORMED = "unresolved dependent movement or inference"
INDEXED_SCOPE = "ill-scoped indexed block or constructor result"
REFUSAL_REASONS = {
    "control/refused_sort_mismatch": ("SortInferenceError.illSorted", ""),
    "gslt/AllOk": ("no formed reading for BoundOk", "BoundOk: loose index"),
    "gslt/Chains": (UNFORMED, "Opaque: nonfunction in application"),
    "gslt/refused_collection_equation": ("ambiguous collection literal in Move", ""),
    "gslt/refused_collection_rewrite": ("ambiguous collection literal in Move", ""),
    "gslt/refused_declared_binding": ("repeated binder arguments for P", ""),
    "gslt/refused_equation_untyped": (UNFORMED, "Loose: loose index"),
    "gslt/refused_exports": (UNFORMED, "Open: Elem absent at use"),
    "gslt/refused_ill_sorted": ("incomplete declaration formation search", "Swap: B at A"),
    "gslt/refused_import": ("missing dependency Missing.module", ""),
    "gslt/refused_inductive_shadowing": (INDEXED_SCOPE, "Cons: Zero shadows a constructor"),
    "gslt/refused_inductives": (INDEXED_SCOPE, "Bad: repeated field f"),
    "gslt/refused_not_instance": ("Processes expects an instance of [Names] at n", ""),
    "gslt/refused_rest_of_result": ("unbound result collection ys in Lose", ""),
    "gslt/refused_rewrite_binder_scope": ("cannot place the dependencies of p in this scope", ""),
    "gslt/refused_rewrite_binder_sort": (UNFORMED, "Exchange: reversed domains"),
    "gslt/refused_two_instances": ("two distinct declarations introduce the same name", ""),
    "gslt/refused_unsorted_variable": ("SortInferenceError.undetermined", ""),
}


def refusal_repairs(options, corpus):
    """Match both diagnostics and require the specific corrected entry on both sides."""
    from check_refusal_repairs import EXTRA
    if REFUSAL_REASONS.keys() != corpus.REFUSALS.keys():
        raise ValueError("the Lean refusal checks and native controls differ")
    with (options.work / "readings.tsv").open() as rows:
        all_rows = list(csv.DictReader(rows, delimiter="\t"))
        defaults = {row["file"]: row for row in all_rows if not row["selector"] and not row["application"]}
        named = {(row["file"],row["selector"]): row for row in all_rows
                 if not row["application"] or row["file"].startswith("repairs/")}
    matched = 0
    with (options.work / "refusals.tsv").open("w") as out:
        report = csv.writer(out, delimiter="\t", lineterminator="\n")
        report.writerow(["case", "native", "lean", "separate_lean_control", "repair", "matched"])
        for key, (needle, control) in REFUSAL_REASONS.items():
            row = defaults.get(f"fixtures/modules/{key}.module", {})
            fixed = defaults.get(f"repairs/{key}.module", {})
            phase, reason, detail = corpus.REFUSALS[key]
            correct = (row.get("status") == "both-refused" and
                       row.get("message") == f'({phase} (gslt:refused "{reason}" {detail}))' and
                       needle in row.get("detail", "") and fixed.get("status") == "checked")
            matched += correct
            report.writerow([key, row.get("message"), row.get("detail"), control,
                             fixed.get("status", "missing"), correct])
        for stem, fixes in EXTRA.items():
            for name, (old, new) in fixes.items():
                row = named.get((f"fixtures/{stem}.module", name), {})
                fixed = named.get((f"repairs/{stem}.module", name), {})
                correct = row.get("status") == "both-refused" and fixed.get("status") == "checked"
                matched += correct
                report.writerow([f"{stem}.{name}",row.get("message"),row.get("detail"),
                                 f"{old} → {new}",fixed.get("status","missing"),correct])
    total = len(REFUSAL_REASONS) + sum(map(len, EXTRA.values()))
    print(f"Individual refusals and repairs {matched}/{total}")
    return matched == total


def strict_requests(options, corpus, observed):
    """Derive the mandatory entry points from the source directories.

    An unselected library needs every named theory instead of a default.
    A source with a supplied context still has its original identity.
    """
    result = {}
    for label, root in (("module", options.gslt_source / "module"), ("fixtures", corpus.FIXTURES)):
        for path in sorted(root.rglob("*.module")):
            name = f"{label}/{path.relative_to(root)}"
            default = observed.get((name, "", ""))
            if not default:
                raise ValueError(f"missing default reading for {name}")
            picks = [""]
            if default["status"] == "needs-selector":
                picks = [s for f, app, s in observed if f == name and not app and s]
                if not picks:
                    raise ValueError(f"library without any named reading for {name}")
            if name in corpus.TYPED_ENTRIES:
                picks.append(corpus.TYPED_ENTRIES[name][0])
            for pick in picks:
                app, selected, notation = corpus.entry_point(options.gslt_source, name, path, pick)
                target = "" if (app, selected) == (path, pick) else app.name
                result[name, pick] = target, selected, notation
    return result


def strict_selectors(options, corpus):
    observed = {}
    with (options.work / "readings.tsv").open() as tab:
        for row in csv.DictReader(tab, delimiter="\t"):
            key = row["file"], row["application"], row["selector"]
            if key in observed:
                raise ValueError(f"duplicate result for {key}")
            observed[key] = row
    required = strict_requests(options, corpus, observed)
    passing = {"conversion", "formation", "replay", "sequent", "derivation", "negative", "refusal"}
    seen = set()
    matched = 0
    with options.strict_ledger.open() as ledger, (options.work / "strict.tsv").open("w") as out:
        report = csv.writer(out, delimiter="\t", lineterminator="\n")
        report.writerow(["file", "application", "selector", "expected", "status"])
        for case in csv.DictReader(ledger, delimiter="\t"):
            original = case["source"], case["theory"]
            if original in seen or original not in required:
                raise ValueError(f"duplicate or extraneous native reading {original}")
            seen.add(original)
            app, selector, notation = required[original]
            if case["interpreted_in"] != (f"{app} {selector}" if app else ""):
                raise ValueError(f"changed application for {original}")
            key = case["source"], app, selector
            wanted = "both-refused" if case["result"] == "refusal" else "checked"
            row = observed.get(key)
            status = row["status"] if row else "missing"
            if row and row["notation"] != notation:
                status = "changed-notation"
            if case["result"] not in passing or case.get("other_reading"):
                status = "native-failure"
            report.writerow([*key, wanted, status])
            matched += status == wanted
        for name, pick in sorted(required.keys() - seen):
            app, selected, _ = required[name, pick]
            report.writerow([name, app, selected, "native reading", "missing"])
    print(f"Strict selector agreement {matched}/{len(required)}")
    return bool(required) and matched == len(required)


def changed_readings(options):
    """What changed since an earlier table. No earlier reading may change its status."""
    csv.field_size_limit(1 << 30)

    def table(path):
        with path.open(newline="") as tab:
            return {(r["file"], r["application"], r["selector"], r["notation"]): r
                    for r in csv.DictReader(tab, delimiter="\t")}

    earlier, now = table(options.earlier), table(options.work / "readings.tsv")
    common = sorted(earlier.keys() & now.keys())
    kept = True
    with (options.work / "changes.tsv").open("w") as out:
        report = csv.writer(out, delimiter="\t", lineterminator="\n")
        report.writerow(["file", "application", "selector", "notation", "field", "earlier", "now"])
        for key in sorted(earlier.keys() ^ now.keys()):
            report.writerow([*key, "reading", *("present" if key in side else "absent" for side in (earlier, now))])
        changed = 0
        for key in common:
            fields = [field for field in ("parameters", "status", "native", "result", "parses", "rules", "obligations")
                      if earlier[key][field] != now[key][field]]
            report.writerows([*key, field, earlier[key][field], now[key][field]] for field in fields)
            changed += bool(fields)
            kept = kept and "status" not in fields
    print(f"Earlier readings {len(earlier)}, now {len(now)}, in both {len(common)}, of them changed {changed}")
    return kept


def main():
    options = parse_args()
    runtime = options.cetta.parent.parent if options.cetta.parent.name == "runtime" else options.cetta.parent
    if options.cetta_root is not None:
        runtime = options.cetta_root.resolve(strict=True)
    sys.path.insert(0, str(runtime / "tests/tcalc"))
    import check_transform_corpus as corpus
    from check_refusal_repairs import CHANGES

    if options.contexts:
        from gslt_applications import declarations
        return declarations(options, runtime, corpus, CHANGES, inputs, text, run_file)

    counts = Counter()
    fields = ("file", "application", "selector", "parameters", "status", "native", "result",
              "detail", "message", "parses", "rules", "notation", "obligations")
    with tempfile.TemporaryDirectory(dir=options.work) as tmp, \
            (options.work / "readings.tsv").open("w", newline="") as output:
        writer = csv.DictWriter(output, fields, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        def exercise(case):
            try:
                with tempfile.TemporaryDirectory(dir=tmp) as local:
                    return list(run_file(options, runtime, corpus, Path(local), *case))
            except (ValueError, OSError, subprocess.TimeoutExpired) as e:
                return [dict(file=case[0], selector=case[3], status="error", detail=str(e))]

        cases = inputs(options, runtime, corpus, Path(tmp), CHANGES)
        with ThreadPoolExecutor(options.jobs) as pool:
            pending = [pool.submit(exercise, case) for case in cases]
            for task in as_completed(pending):
                for row in task.result():
                    counts[row["status"]] += 1
                    if "rules" in row:
                        row["rules"] = json.dumps(row["rules"], ensure_ascii=False)
                    if "obligations" in row:
                        row["obligations"] = json.dumps(row["obligations"], ensure_ascii=False)
                    writer.writerow(row)
                output.flush()
    print(" ".join(f"{key}={counts[key]}" for key in sorted(counts)))
    kept = changed_readings(options) if options.earlier else True
    supplied = verify_applications(options, corpus)
    if options.strict_ledger:
        strict = strict_selectors(options, corpus)
        if not refusal_repairs(options, corpus) or not strict:
            return 1
    if not kept or not supplied or not counts or set(counts) - {"checked", "review-refusal", "open-interface", "both-refused", "needs-arguments", "needs-selector"}:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
