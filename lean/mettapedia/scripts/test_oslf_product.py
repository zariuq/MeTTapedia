#!/usr/bin/env python3
"""Qualify the OSLF command line, file loader and shipped acceptance matrices.

Errors must fail the process, including when a matrix expects suspension.
Successful suspended queries remain successful commands. The checks exercise
the executable's selected reading; they do not assert general core adequacy.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def rho_cases():
    """Spatial and temporal observations in the typed reflective reading."""
    zero = "PZero"
    channel = f"(NQuote {zero})"
    output = f"(POutput {channel} {zero})"
    receive = f"(PInput {channel} (lam {zero}))"
    redex = f"(bag {receive} {output})"
    two = "(split bag (nonEmpty bag) (nonEmpty bag))"
    dual = "(everySplit bag (empty bag) (empty bag))"
    pair = "(split bag (built PInput top top) (built POutput top top))"
    repeated = f"(split bag (single bag (is {output})) (single bag (is {output})))"
    cases = []

    def add(query, subject, expected, rounds=6, settings=""):
        answer = {True: "established", False: "refuted", None: "suspended"}[expected]
        cases.append((query, subject, rounds, answer, settings))

    for term in (redex, f"(bag {output} {receive})",
                 f"(bag (bag {output} {zero}) (bag {zero} {receive}) {zero})",
                 f"(bag {output} (PInput (NQuote (PDrop {channel})) (lam {zero})))"):
        for query, answer in [(two, True), (dual, False), (pair, True), (repeated, False),
                              ("(dia (empty bag))", True), ("(box (nonEmpty bag))", False),
                              (f"(single bag (is {redex}))", True),
                              (f"(everySingle bag (isNot {redex}))", False),
                              ("(dia (single bag (empty bag)))", True),
                              (f"(dia {two})", False)]:
            add(query, term, answer)
    for term in (zero, "(bag)", "(bag PZero PZero)", "(bag (bag) PZero)"):
        for query, answer in [("(empty bag)", True), ("(single bag top)", True),
                              ("(everySingle bag bot)", False), (two, False), (dual, True),
                              ("(split bag (empty bag) (empty bag))", True)]:
            add(query, term, answer)
    for term in (f"(PInput {channel} (lam {redex}))", f"(POutput {channel} {redex})",
                 f"(NQuote {redex})", f"(POutput (NQuote {redex}) PZero)"):
        add(two, term, False)
        add("(dia top)", term, False)
    for term in (channel, "(lam PZero)"):
        add("(single bag top)", term, False)
        add("(everySingle bag bot)", term, True)
        add("(split bag top top)", term, False)
        add("(everySplit bag bot bot)", term, True)
    duplicate = f"(bag {output} {output})"
    for query, answer in [(repeated, True), (two, True),
                          ("(single bag (built POutput top top))", False),
                          ("(everySingle bag (built POutput top top))", False),
                          ("(single bag top)", True), ("(single set top)", False)]:
        add(query, duplicate, answer)
    add(two, output, False)
    add(dual, output, True)
    add("(nonEmpty bag)", output, True)
    add("(built PInput top (single bag top))", receive, False)
    add("(built NQuote (built PDrop top))", channel, True)
    add("(everyBuilt NQuote (built PZero))", channel, False)
    add("(built NQuote (built POutput top top))", channel, False)
    reflective = f"(bag (PInput {channel} (lam (PDrop (bvar 0)))) {output})"
    add("(dia (is PZero))", reflective, True)
    add("(box (single bag (empty bag)))", reflective, True)
    for fuel in (1, 2, 3):
        add(two, redex, True, settings=f"fuel={fuel}")
    add(two, redex, None, settings="fuel=0")
    add(two, redex, None, rounds=0)

    # Count distinct voters by identity. A repeated message still takes
    # two places in a parallel decomposition.
    votes = [f"(POutput (NQuote {identity}) {zero})" for identity in (zero, output, receive)]
    first, second, third = [f"(split bag (single bag (is {v})) top)" for v in votes]
    quorum = f"(or (and {first} {second}) (or (and {first} {third}) (and {second} {third})))"
    add(quorum, duplicate, False)
    add(quorum, f"(bag {votes[2]} {votes[0]})", True)
    add(quorum, f"(bag {votes[1]} {votes[1]} {votes[2]})", True)
    add(f"(and {quorum} (dia (not {quorum})))", f"(bag {receive} {votes[0]} {votes[1]})", True)

    # A growing process repeatedly delivers a copy of itself and adds a
    # waiting receiver. The split does not depend on closing that graph.
    drop = "(PDrop (bvar 0))"
    copy = f"(PInput {channel} (lam (bag {drop} {drop} (POutput {channel} {drop}))))"
    growing = f"(bag {copy} (POutput {channel} {copy}))"
    add(two, growing, True)
    add(pair, growing, True)
    add(f"(dia {two})", growing, True)
    # Name equality compares an entire quoted process, including its
    # parallel components. Permuting these preserves communication.
    shifted = f"(bag PZero (POutput {channel} {copy}) (bag {copy} PZero))"
    guard = f"(PInput (NQuote {growing}) (lam {zero}))"
    named = f"(bag {guard} (POutput (NQuote {shifted}) {zero}))"
    different = f"(bag {guard} (POutput (NQuote {copy}) {zero}))"
    for term, matches in [(named, True), (different, False)]:
        add("(dia (empty bag))", term, matches)
        add("(box (nonEmpty bag))", term, not matches)
        add(pair, term, True)

    # Force the finite-region method through singleton observations
    # under both fixed points, including a dual pair with communication.
    for query, outcomes in [
        ("(mu X (single bag X))", (False, False, False, False)),
        ("(nu X (single bag X))", (True, True, True, False)),
        ("(mu X (everySingle bag X))", (False, False, False, True)),
        ("(nu X (everySingle bag X))", (True, True, True, True)),
        ("(mu X (or (empty bag) (single bag (dia X))))", (True, False, True, False)),
        ("(nu X (and (nonEmpty bag) (everySingle bag (box X))))", (False, True, False, True)),
    ]:
        for term, answer in zip((redex, output, zero, channel), outcomes, strict=True):
            add(query, term, answer)
    return cases


def rho_label_cases():
    """A rule path chooses witnesses. The formula still counts endpoint classes."""
    zero = "PZero"
    name = f"(NQuote {zero})"
    waiting = f"(PInput {name} (lam {zero}))"
    send = f"(POutput {name} {zero})"
    redex = f"(bag {waiting} {send})"
    regrouped = f"(bag (bag {send} {zero}) {zero} (bag {waiting}))"
    duplicate = f"(bag {send} {waiting} {waiting} {send})"
    for count in (0, 1, 2, 5, 12):
        def frames(label):
            return "(under ParCong " * count + label + ")" * count

        for end, exists in (("(rule Comm)", True), ("(rule ParCong)", True), ("(under Comm any)", False)):
            label = frames(end)
            yield f"(dia {label} (empty bag))", redex, exists
            yield f"(box {label} (nonEmpty bag))", regrouped, not exists
            yield f"(dia {label} top)", send, False
            yield f"(box {label} bot)", zero, True
    label = "(under ParCong (rule Comm))"
    yield f"(split bag (dia {label} (empty bag)) (dia {label} (empty bag)))", duplicate, True
    yield f"(and (dia {label} top) (dia (rule 0) top))", redex, True
    yield f"(atLeast 1 forward {label} top)", duplicate, True
    yield f"(atLeast 2 forward {label} top)", duplicate, False
    yield f"(allButFewer 2 forward {label} bot)", duplicate, True
    yield f"(mu X (or (empty bag) (dia {label} X)))", duplicate, True
    yield f"(nu X (and (nonEmpty bag) (box {label} X)))", duplicate, False
    yield f"(nu X (and (nonEmpty bag) (box {label} X)))", send, True
    yield f"(single bag (dia {label} top))", zero, False
    yield f"(built NQuote (dia {label} top))", f"(NQuote {redex})", True


def ownership_cases(plain, stationary, renamed, world, scope, resolved):
    """The world, a lexical binder, and a restriction quotient have different observations."""
    good = "(Run (New (lam p (Lend (bvar 0) (lam x (Back (bvar 0) (Write (bvar 1) (Free (bvar 1) Done))))))))"
    early = "(Run (New (lam p (Lend (bvar 0) (lam x (Free (bvar 1) (Back (bvar 0) (Write (bvar 1) Done))))))))"
    write = "(Run (New (lam p (Lend (bvar 0) (lam x (Write (bvar 1) (Back (bvar 0) (Free (bvar 1) Done))))))))"
    wrong = good.replace("(Back (bvar 0)", "(Back (bvar 1)")
    renamed_binders = good.replace("lam p", "lam z").replace("lam x", "lam z")
    shadow = "(Run (New (lam p (New (lam p (Free (bvar 0) Done))))))"

    def modal(n, x="top"):
        return "(dia " * n + x + ")" * n

    def inner(x):
        return f"(PiNu (lam (PiNu (lam {x}))))"

    def wrapped(x):
        return f"(World None (bag {x}))"

    def worker(a, b):
        return f"(Run (Lend {a} (lam x (Lend {b} (lam y (Back (bvar 0) (Back (bvar 1) Done)))))))"

    final = "(reach " + inner("(Run Done)") + ")"
    final_world = "(reach (World (More (More None (fvar a)) (fvar aa)) (bag (Run Done))))"
    early_deadlock = modal(2, "(box bot)")
    alloc = "allocate=FreshAtom"
    rows = []

    def add(language, subject, query, outcome, budget=8, fuel=5, settings=""):
        if outcome is None:
            result = "suspended"
        else:
            result = "established" if outcome else "refuted"
        rows.append(f"{language} | {query} | {subject} | {budget} | {result} | fuel={fuel} {settings}".strip())

    for subject, finishes in [(good, True), (early, False), (write, False), (wrong, False),
                              (renamed_binders, True)]:
        for query, answer in [(modal(5), finishes), (modal(6), False),
                              (early_deadlock, not finishes)]:
            add(plain, subject, query, answer)
            add(world, wrapped(subject), query, answer, settings=alloc)
        add(plain, subject, final, finishes)
        add(world, wrapped(subject), final_world, finishes, settings=alloc)
    add(plain, f"(bag PiNil (bag {good}) PiNil)", final, True)
    add(plain, good, "(reach (Run Done))", False)
    add(plain, good, "(dia (rule DoNew) top)", True)
    add(plain, good, "(dia (rule ResCong) top)", False)
    add(world, wrapped(good), "(dia (rule DoNew) top)", True, settings=alloc)
    add(world, wrapped(good), "(dia (rule DoFree) top)", False, settings=alloc)
    add(world, wrapped(good), final_world, None, budget=2, settings=alloc)
    add(plain, good, "(dia (dia (under ResCong (rule DoLend)) top))", True)
    add(plain, good, "(dia (dia (rule DoLend) top))", False)
    add(plain, good, modal(3), None, fuel=1)
    add(plain, good, final, None, budget=2)
    add(stationary, good, modal(1, "(box bot)"), True)
    add(stationary, good, modal(2), False)
    add(stationary, good, final, False)
    add(renamed, good.replace("Run", "Execute").replace("New", "Get"),
        final.replace("PiNu", "Scope").replace("Run", "Execute"), True)
    add(world, wrapped(shadow),
        "(reach (World (More (More None (fvar a)) (fvar aa)) (bag (Owned (fvar a)) (Run Done))))",
        True, settings=alloc)
    add(world, wrapped(shadow),
        "(reach (World (More (More None (fvar a)) (fvar aa)) (bag (Owned (fvar aa)) (Run Done))))",
        False, settings=alloc)
    p, q = "(fvar p)", "(fvar q)"
    for a, b, stuck in [(p, q, False), (q, p, True)]:
        pair = (f"(World (More (More None {p}) {q}) (bag (Owned {p}) (Owned {q})"
                f" {worker(p, q)} {worker(a, b)}))")
        for query, answer in [(early_deadlock, stuck), (modal(8), True), (modal(9), False)]:
            add(world, pair, query, answer, budget=24, settings=alloc)

    done = "(reach (Run Done))"
    outer = "(reach (PiNu (lam (bag (Owned (bvar 0)) (Run Done)))))"

    def path(action, depth):
        return "(dia " + "(under ResCong " * depth + f"(rule {action})" + ")" * depth + " top)"

    for subject, finishes in [(good, True), (early, False), (write, False), (wrong, False),
                              (renamed_binders, True)]:
        add(scope, subject, done, finishes)
        add(scope, subject, modal(5, "(is (Run Done))"), finishes)
        add(scope, subject, early_deadlock, not finishes)
        add(scope, subject, modal(6), False)
    add(scope, good, modal(4, "(is (Run Done))"), False)
    add(scope, good, modal(5, "(box bot)"), True)
    # The finite questions need no fixed-point rounds. The maximal
    # active depth here is two names plus one round for the reaction.
    for program, answer in [(good, True), (wrong, False)]:
        add(scope, program, modal(5, "(is (Run Done))"), answer, budget=0, fuel=3)
    add(scope, good, modal(5, "(is (Run Done))"), None, budget=0, fuel=2)
    add(scope, good, "(and (box (isNot (Run Done))) (dia (rule DoNew) top))", True, budget=0, fuel=1)
    add(scope, good, "(or (dia (rule DoBack) top) (box (rule DoNew) bot))", False, budget=0, fuel=1)
    add(scope, good, done, None, budget=2)
    add(scope, good, done, None, fuel=1)
    add(scope, good, "(dia (rule ResCong) top)", True)
    add(scope, good, "(dia (under DoNew any) top)", False)
    add(scope, good, "(dia (under ResCong (under DoNew any)) top)", False)
    add(scope, good, "(dia (under ResCong (under ResCong (rule ResCong))) top)", True)
    add(scope, good, path("DoLend", 3), False)
    add(scope, good, path("DoNew", 4), None, fuel=0)
    add(scope, shadow, outer, True)
    add(scope, shadow, done, False)
    add(scope, f"(bag PiNil (bag PiNil {good}))", done, True)

    # A path to a particular rule must expose every distinct name in
    # its selected multiset. The path can also add unused binders.
    for offset, (action, names) in enumerate([
        ("DoNew", 0), ("DoLend", 1), ("DoBack", 2), ("DoWrite", 1), ("DoFree", 1)
    ]):
        for depth in (0, 1, 2, 4):
            add(scope, good, modal(offset, path(action, depth)), depth >= names)

    a, b = "(bvar 1)", "(bvar 0)"
    swapped = inner(f"(bag (Owned {b}) (Owned {a}) (Run (Free {a} Done)))")
    duplicate = f"(PiNu (lam p (bag (Owned {b}) (Owned {b}) (Run (Free {b} Done)))))"
    isolated = f"(PiNu (lam p (bag (Run (New (lam q Done))) (Owned {b}))))"
    shared = f"(PiNu (lam p (bag (Run (Back {b} Done)) (Lent {b} {b}))))"
    for subject in (swapped, duplicate):
        add(scope, subject, path("DoFree", 0), False)
        add(scope, subject, path("DoFree", 1), True)
        add(scope, subject, outer, True)
        add(scope, subject, done, False)
    add(scope, isolated, path("DoNew", 0), True)
    add(scope, shared, path("DoBack", 0), False)
    add(scope, shared, path("DoBack", 1), True)
    # Under the first loan's binder, the second pointer is one
    # de Bruijn position farther out. Every worker returns both loans.
    for first, second, stuck in [(a, a, False), (b, "(bvar 2)", True)]:
        pair = inner(f"(bag (Owned {a}) (Owned {b}) {worker(a, a)} {worker(first, second)})")
        for query, answer in [(early_deadlock, stuck), (modal(8), True), (modal(9), False)]:
            add(scope, pair, query, answer, fuel=6)
    add(resolved, good.replace("Run", "Execute").replace("New", "Get"),
        done.replace("Run", "Execute"), True)
    add(resolved, good.replace("Run", "Execute").replace("New", "Get"),
        path("DoGet", 2).replace("ResCong", "Inside"), True)

    return "\n".join(rows) + "\n", len(rows), good, wrapped(good)


def main():
    lean = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--oslf", type=Path, default=lean / ".lake/build/bin/oslf")
    parser.add_argument("--timeout", type=float, default=120)
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir(parents=True, exist_ok=False)
    exe = args.oslf.resolve()
    examples = lean / "artifacts/oslf-languages"
    inputs = [Path(__file__), exe, *examples.glob("*.module"), *examples.glob("*.defs"),
              *examples.glob("ownership/*.module"), examples / "matrix.txt", examples / "acceptance.txt"]
    inputs += [lean / "Mettapedia/OSLF/NativeTypes/Product" / name
               for name in ["Main.lean", "Query.lean", "ModuleInput.lean", "OneCore.lean",
                            "CertifiedForms.lean", "RhoQueries.lean", "RhoDepth.lean", "LabelledQueries.lean",
                            "ScopeCoverage.lean", "OwnershipControls.lean"]]
    inputs += [lean / "Mettapedia/GSLT/LanguageDef/ModuleSource/Loader.lean"]
    inputs += [lean / "Mettapedia/OSLF/NativeTypes/GeneratedLogic" / name
               for name in ["RhoCanonicalForms.lean", "RhoPresentations.lean", "CanonicalPresentations.lean",
                            "PresentedDescent.lean", "ContextLabels.lean", "InterpretedLabels.lean",
                            "LabelReduction.lean", "RhoLabels.lean", "LocalModalSearch.lean",
                            "PermutationPresentations.lean", "WorldAllocation.lean", "WorldQueries.lean",
                            "BagCanonicalForms.lean", "BagCanonicalParts.lean", "ScopedBagAtoms.lean",
                            "ScopedBagNormalization.lean", "ScopedBagCongruence.lean", "ScopedBagFrames.lean",
                            "ScopedBagPresentations.lean", "ScopedBagTransfer.lean", "ScopedBagQueries.lean",
                            "ScopedBagFuel.lean"]]
    inputs += sorted((lean / "Mettapedia/OSLF/NativeTypes/GeneratedLogic").glob("RestrictedBag*.lean"))
    pins = {str(path): sha(path) for path in inputs}
    results = []

    def write(name, text):
        path = work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        pins[str(path)] = sha(path)
        return path

    def run(label, words, *, success, contains=(), rows=None):
        command = ["lake", "env", str(exe), *map(str, words)]
        completed = subprocess.run(command, cwd=lean, capture_output=True,
                                   text=True, timeout=args.timeout)
        (work / (label + ".out")).write_text(completed.stdout)
        (work / (label + ".err")).write_text(completed.stderr)
        combined = completed.stdout + completed.stderr
        passed = (completed.returncode == 0) == success
        passed = passed and all(fragment in combined for fragment in contains)
        if success:
            passed = passed and "FAIL " not in combined and "error:" not in combined
        if rows is not None:
            summaries = re.findall(r"^(\d+) of (\d+) rows as expected,", completed.stdout, re.M)
            passed = passed and summaries == [(str(rows), str(rows))]
            passed = passed and len(re.findall(r"^ok   ", completed.stdout, re.M)) == rows
        result = {"name": label, "passed": passed, "exit": completed.returncode,
                  "expected_success": success, "rows": rows, "command": command}
        results.append(result)
        print(json.dumps(result), flush=True)
        (work / "results.json").write_text(json.dumps(results, indent=2) + "\n")
        if not passed:
            raise RuntimeError(label + ": command contract failed")
        return completed.stdout

    def query(label, file, formula="(dia top)", term="CNil", *settings, **checks):
        return run(label, [file, formula, term, *settings], **checks)

    for name in ["acceptance", "matrix"]:
        file = examples / (name + ".txt")
        count = sum(bool(line.strip()) and not line.lstrip().startswith("#")
                    for line in file.read_text().splitlines())
        if count == 0:
            raise RuntimeError("empty shipped matrix: " + name)
        run(name, ["--matrix", file], success=True, rows=count)

    world = examples / "ownership/OwningHO.module"
    scope = examples / "ownership/OwningScope.module"
    plain_text = re.sub(r"    Equations \{.*?    \}\n", "", scope.read_text(), count=1, flags=re.S)
    if "Equations" in plain_text or "ResCong" not in plain_text:
        raise RuntimeError("expected the restriction laws followed by a congruence")
    plain = write("Plain.module", plain_text)
    stationary = write("NoCong.module", re.sub("      ResCong .*\n", "", plain_text))

    def reorder(source):
        changed = (source.replace("PiNu", "Scope").replace("OwningScope", "RenamedScope")
                   .replace("Run", "Execute").replace("New", "Get").replace("Name", "Atom")
                   .replace("ResCong", "Inside").replace("x0", "loc").replace("PiNil", "Zero")
                   .replace("PiPar", "Many").replace("Proc", "State").replace("Prog", "Code"))
        before, _, clauses = changed.partition("    Rewrites {\n")
        changes, _, after = clauses.partition("    }\n")
        reversed_rows = "".join(reversed(changes.splitlines(keepends=True)))
        return before + "    Rewrites {\n" + reversed_rows + "    }\n" + after

    renamed = write("Reordered.module", reorder(plain_text))
    resolved = write("ReorderedWithLaws.module", reorder(scope.read_text()))
    rows, count, good, wrapped = ownership_cases(plain, stationary, renamed, world, scope, resolved)
    fixture = write("ownership.matrix", rows)
    run("ownership", ["--matrix", fixture], success=True, rows=count)
    query("ownership-world", world, "(dia top)", wrapped, "8", "allocate=FreshAtom", success=True,
          contains=("FreshAtom allocates", "budget 8: established"))
    query("ownership-plain", plain, "(dia top)", good, "8", success=True,
          contains=("lexical binders", "budget 8: established"))
    query("ownership-quotient", scope, "(reach (Run Done))", good, "2", "8", "fuel=5", success=True,
          contains=("scope extrusion", "budget 2: suspended", "budget 8: established, by a certified decider"))
    query("ownership-no-relation", world, "top", wrapped, "8", "allocate=Unbound",
          success=False, contains=("no binary request",))
    query("ownership-duplicate", world, "top", wrapped, "8", "allocate=FreshAtom", "allocate=FreshAtom",
          success=False, contains=("supplied only once",))
    query("ownership-eq", world, "top", wrapped, "8", "allocate=eq",
          success=False, contains=("external relation",))
    allocator = write("allocate.tables", "(FreshAtom None None)\n")
    query("ownership-collision", world, "top", wrapped, "8", "allocate=FreshAtom", f"tables={allocator}",
          success=False, contains=("both supply FreshAtom",))

    rho = examples / "Rho.module"
    spatial = rho_cases()
    spatial_file = write("rho.matrix", "".join(
        f"{rho} | {q} | {term} | {budget} | {answer}" + (f" | {settings}" if settings else "") + "\n"
        for q, term, budget, answer, settings in spatial))
    run("rho-spatial", ["--matrix", spatial_file], success=True, rows=len(spatial))
    q, subject, *_ = spatial[0]
    query("rho-spatial-resumed", rho, q, subject, "0", "6", success=True,
          contains=("budget 0: suspended", "budget 6: established, by a certified decider"))
    q, subject, *_ = next(case for case in spatial if case[0].startswith("(dia (split")
                          and "(bvar 0)" in case[1] and case[3] == "established")
    query("rho-growing-budget", rho, q, subject, "0", "6", "24", success=True,
          contains=("budget 0: suspended", "budget 6: established, by a certified decider",
                    "budget 24: established, by a certified decider"))
    table = write("rho-extra.tables", "(Unused A)\n")
    _, subject, *_ = spatial[0]
    query("rho-with-table", rho, "(dia (single bag (empty bag)))", subject, "6",
          f"tables={table}", success=True, contains=("budget 6: established",))
    query("rho-with-table-negative", rho, "(box (nonEmpty bag))", subject, "6",
          f"tables={table}", success=True, contains=("budget 6: refuted",))

    labelled = list(rho_label_cases())
    paths = write("rho-labels.matrix", "".join(
        f"{rho} | {q} | {term} | 6 | {'established' if yes else 'refuted'} | fuel=1\n"
        for q, term, yes in labelled))
    run("rho-labelled", ["--matrix", paths], success=True, rows=len(labelled))
    q, subject, _ = labelled[4]
    query("rho-labelled-resumed", rho, q, subject, "0", "6", "fuel=1", success=True,
          contains=("Using rule witnesses", "budget 0: suspended", "budget 6: established"))
    query("rho-labelled-table", rho, q, subject, "6", "fuel=1", f"tables={table}", success=True,
          contains=("Using rule witnesses", "budget 6: established"))
    query("rho-labelled-zero-fuel", rho, q, subject, "6", "fuel=0", success=True,
          contains=("budget 6: suspended",))

    # PiBody and LamBody step in a scoped premise. The body applies
    # (λz.λy.z) to the ambient variable, which must keep its outer binder.
    peano = examples / "Peano.module"
    domain = "(Srt SortType)"
    constant = f"(Lam {domain} (lam (Lam {domain} (lam (bvar 1)))))"
    steps = []
    for binder in ("Lam", "Pi"):
        subject = f"({binder} {domain} (lam (App {constant} (bvar 0))))"
        for index, verdict in [(1, "established"), (0, "refuted")]:
            target = f"({binder} {domain} (lam (Lam {domain} (lam (bvar {index})))))"
            steps.append(f"{peano} | (dia (is {target})) | {subject} | 6 | {verdict} | fuel=5 hints=0\n")
    run("peano-scoped", ["--matrix", write("peano.matrix", "".join(steps))],
        success=True, rows=len(steps))

    coins, halting = examples / "Coins.module", examples / "Halting.module"
    ccs, recursive = examples / "CCS.module", examples / "CCSRec.module"
    definitions = "definitions=" + str(examples / "CCSRec.defs")
    query("established", coins, "(dia (is H))", "Toss", "4", success=True,
          contains=("budget 4: established",))
    query("refuted", coins, "(dia top)", "H", "4", success=True,
          contains=("budget 4: refuted",))
    query("observation-wrong-payload", coins, "(dia top)", "(Show Z)", "4", success=False,
          contains=("no declared carrier",))
    query("observation-reveal", coins, "(dia (is T))", "(Show T)", "4", success=True,
          contains=("independently typed endpoints", "budget 4: established"))
    changed_coin = write("Renamed.module",
                         coins.read_text().replace("Coins", "Renamed").replace("Reveal", "Unseal"))
    query("observation-renamed", changed_coin, "(dia (is H))", "(Show H)", "4", success=True,
          contains=("budget 4: established",))
    bad_coin = write("Mistyped.module", coins.read_text().replace('"Reveal" . s:Side', '"Reveal" . s:Nat'))
    query("observation-ill-sorted", bad_coin, "top", "Toss", success=False, contains=("rule Reveal",))
    for index, verdict in [(1, "established"), (0, "refuted")]:
        target = f"(Lam (lam (Lam (lam (bvar {index})))))"
        query(f"scoped-premise-output-{index}", examples / "ScopedOutput.module",
              f"(dia (is {target}))", "(Lam (lam (f (bvar 0))))", "4", success=True,
              contains=(f"budget 4: {verdict}",))
    term = "(Counter (Succ (Succ (Succ (Succ Zero)))))"
    resumed = query("resumed", halting, "(reach Halted)", term, "2", "4", "6",
                    success=True, contains=("budget 4: suspended", "budget 6: refuted"))
    fresh = query("fresh", halting, "(reach Halted)", term, "6", success=True,
                  contains=("budget 6: refuted",))
    if [line for line in resumed.splitlines() if line.startswith("budget 6:")] != [
            line for line in fresh.splitlines() if line.startswith("budget 6:")]:
        raise RuntimeError("resumed and fresh answers differ")
    query("invalid-setting", ccs, "(dia top)", "CNil", "fuel=oops", success=False,
          contains=("not a fuel",))
    query("unknown-setting", ccs, "(dia top)", "CNil", "unknown=1", success=False,
          contains=("unknown setting",))
    query("invalid-formula", ccs, "(reach", "CNil", success=False, contains=("oslf:",))
    query("stray-argument", ccs, "(dia top)", "CNil", "4oops", success=False,
          contains=("unexpected argument",))
    query("missing-definitions", recursive, success=False, contains=("definitions",))
    query("wrong-definitions", ccs, "(dia top)", "CNil", definitions, success=False,
          contains=("only CCS with recursion takes definitions",))
    query("duplicate-definitions", recursive, "(dia top)", "CNil", definitions, definitions,
          success=False, contains=("definitions may be supplied only once",))
    invalid = write("invalid-definitions.matrix",
                    f"{ccs} | (dia top) | CNil | 0 | open | {definitions}\n")
    run("invalid-matrix-open", ["--matrix", invalid], success=False,
        contains=("only CCS with recursion takes definitions", "0 of 1 rows as expected"))

    def simple(module, first="A", second="B", imports=""):
        return (imports + f"Module {module} {{ Theory Steps() {{ Types {{ State; }}\n"
                f'Terms {{ {first}. |- "first" : State; {second}. |- "second" : State; }}\n'
                f"Rewrites {{ Move: ({first}) ~> ({second}); }} }} theory Steps() }}\n")

    write("nested/Leaf.module", simple("Leaf"))
    write("nested/Middle.module", 'import "Leaf.module" as l\n'
          "Module Middle { Theory Steps() { l.Steps() } theory Steps() }\n")
    root = write("Root.module", '/- Module NotTheModule is a comment. -/\n'
                 'import "nested/Middle.module" as m\n'
                 "Module Root { Theory Steps() { m.Steps() } theory Steps() }\n")
    query("nested-relative-import", root, "(reach B)", "A", "4", success=True,
          contains=("budget 4: established",))
    query("nested-relative-negative", root, "(reach A)", "B", "4", success=True,
          contains=("budget 4: refuted",))
    input_module = write("Input.module", simple("Input"))
    query("module-named-input", input_module, "(reach B)", "A", "4", success=True,
          contains=("budget 4: established",))
    imported_input = write("ImportedInput.module", 'import "Input.module" as i\n'
                           "Module ImportedInput { Theory Steps() { i.Steps() } theory Steps() }\n")
    query("import-named-input", imported_input, "(reach B)", "A", "4", success=True,
          contains=("budget 4: established",))
    write("CycleA.module", simple("CycleA", imports='import "CycleB.module" as b\n'))
    write("CycleB.module", simple("CycleB", imports='import "CycleA.module" as a\n'))
    query("import-cycle", work / "CycleA.module", "top", "A", success=False,
          contains=("cyclic module import",))
    missing = write("MissingImport.module", simple("MissingImport", imports='import "Missing.module" as m\n'))
    query("missing-import", missing, "top", "A", success=False, contains=("Missing.module",))
    first = write("first/Shared.module", simple("Shared"))
    second = write("second/Shared.module", simple("Shared", "X", "Y"))
    roots = write("independent-roots.matrix", f"{first} | (reach B) | A | 4 | established\n"
                  f"{second} | (reach Y) | X | 4 | established\n")
    run("independent-module-roots", ["--matrix", roots], success=True, rows=2)
    malformed = write("Malformed.module", "Module Malformed {\n")
    query("malformed-module", malformed, "top", "A", success=False,
          contains=("Malformed.module:2:0:", "unexpected end of input"))

    changed = [name for name, digest in pins.items() if sha(name) != digest]
    qualification = {"passed": not changed and all(row["passed"] for row in results),
                     "checks": len(results), "results": results, "input_pins": pins,
                     "changed_inputs": changed, "general_core_adequacy": False,
                     "scope": "CLI status/error contract, module loading, resumption and shipped matrices"}
    (work / "qualification.json").write_text(json.dumps(qualification, indent=2) + "\n")
    if not qualification["passed"]:
        raise RuntimeError("product qualification failed or inputs changed")


if __name__ == "__main__":
    main()
