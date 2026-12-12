#!/usr/bin/env python3
"""Check that the compiler's rendered tcalc source is data in both hosts."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_authored_he_writer import DIALECTS, outcome, q, run_metta, write
from check_authored_scoped_dock import ROOT
from check_equation_emission_vectors import require


GUARDED = """(store set)
(step every)
(one 1)
(one 4)
(rule first (read (one $x)) (check (< $x 3)) (make (two $x)))
"""

BRANCHING = """(store set)
(step one)
(seed)
(rule leaf (take (seed)) (make (leaf)))
(rule climb (take (seed)) (make (grow z)))
(rule continue (take (grow $n)) (make (grow (s $n))))
"""

FIXTURES = ("checks_scope_rule", "checks_two_restrictions",
            "observe_default_policy_admitted", "observe_default_policy_refused", "observe_default_no_fuel",
            "observe_clock_one_step_no", "observe_clock_cut", "observe_clock_four",
            "observe_clock_must", "observe_clock_normal_form", "observe_clock_invariant_all")


def source_call(operation, source, profile, pattern=None):
    args = f"{q(source)} {q(profile)}" + ("" if pattern is None else " " + q(pattern))
    return f"(__cetta_tcalc_source_{operation} {args})"


def atom_call(dialect, operation, source, profile, pattern=None, *, guard=False):
    held = "(quote $program)" if dialect == "petta" and guard else "$program"
    code = q("(\n" + source + "\n)")
    args = f"{held} {q(profile)}" + ("" if pattern is None else " " + pattern)
    return f"(let $program (parse {code}) (tcalc:{operation} {args}))"


def call_controls(binary, original, library, legacy):
    bag = "(step one) (store multiset) (quote (datum a)) (quote (datum a))"
    same = "(step one) (store multiset) (pair a a) (pair a b) (pair c c) (pair c c)"
    open_atoms = "(step one) (store multiset) (pair $same $same) (pair $same $other)"
    for dialect in DIALECTS:
        def candidate(form):
            return run_metta(binary, dialect, library, form)

        for operation, source, profile, pattern, guard in (
            ("query", GUARDED, "budget=3", "(two $goal)", True),
            ("query", GUARDED, "budget=1", "(two $goal)", True),
            ("outcomes", GUARDED, "budget=3;observe=run", None, True),
            ("outcomes", bag, "budget=2", None, False),
            ("query", same, "budget=2", "(pair $v $v)", False),
            ("query", open_atoms, "budget=2", "(pair a a)", False),
            ("query", BRANCHING, "budget=3", "(missing)", False),
        ):
            former = atom_call(dialect, operation, source, profile, pattern, guard=guard)
            expected = run_metta(original, dialect, legacy, former)
            require(candidate(former) == expected, ("atom interface changed", dialect, operation, profile))
            if operation == "outcomes":
                # The CLI reads this exact text without using a host quote.
                cli = subprocess.run([original, "--lang", "tcalc", "--profile", profile, "/dev/stdin"],
                                     input=source, text=True, capture_output=True, check=True)
                require(not cli.stderr, ("source reference emitted diagnostics", cli.stderr[:240]))
                expected = "(" + " ".join(cli.stdout.splitlines()) + ")"
            actual = candidate(source_call(operation, source, profile, pattern))
            require(actual == expected, ("source handoff changed the result", dialect, operation,
                                         source[:55], profile, expected[:320], actual[:320]))

        guarded = candidate(source_call("query", GUARDED, "budget=3", "(two $goal)"))
        require("(answers (outcome (one 1) (one 4) (two 1)) (two 1))" in guarded and
                "(finished true)" in guarded, ("guard did not run in tcalc", dialect))
        chosen = candidate(source_call("query", same, "budget=2", "(pair $v $v) ; one pattern"))
        require("(pair a a) (pair c c) (pair c c)) (explored " in chosen,
                ("query lost multiplicity or independent occurrences", dialect))
        erased = candidate(source_call("outcomes", bag, "budget=2"))
        require("(outcome (quote (datum a)) (quote (datum a)))" in erased,
                ("quote was confused with transport", dialect))

        partial = source_call("query", BRANCHING, "budget=3", "(missing)")
        refused = candidate(f"(gslt:query-answers {partial})")
        require(refused.startswith("(check-failed ") and "(answers (outcome (leaf)))" in refused and
                "(finished false)" in refused, ("unfinished path authorized a negative result", dialect))
        require(candidate(f"(gslt:query-answers {source_call('query', GUARDED, 'budget=3', '(missing)')})")
                == "LNil", ("completed absence was refused", dialect))
        flags = candidate('(classes (gslt:ph-closed "a:P") (gslt:ph-closed "a:closed:Q"))')
        require(flags.lower() == "(classes false true)", ("binder-dependent input erased", dialect, flags))
        require(candidate('(gslt:skolem-label 1 "Proc" (tbase "Name"))') == '"skolem1:Proc:Name"',
                ("syntactic type computation was printed as a label", dialect))
        rests = candidate('(gslt:acu-rests bag (some "l") (some "r") (Matched LNil LNil LNil))')
        require(rests.count('(some "z0")') == 2 and "gslt:length" not in rests,
                ("the shared fresh rest did not use its numeric position", dialect, rests[:300]))
        full, tail = q("; heading\n(one)\n(two)"), q("(one)\n(two)")
        require(candidate(f"(if (== (gslt:obs-after-first-line {full}) {tail}) verified wrong)") == "verified",
                ("header removal did not preserve the program text", dialect))

        for pattern, reason in (("", "a form was expected"), ("(two", "never closed"),
                                ("(two 1) (two 4)", "exactly one pattern")):
            fail = candidate(source_call("query", GUARDED, "budget=3", pattern))
            require("(Error " in fail and reason in fail and "(explored " not in fail,
                    ("an invalid pattern was not refused", dialect, pattern, fail[:250]))
        fail = candidate(source_call("outcomes", "(store set) (one", "budget=3"))
        require("(Error " in fail and "(explored " not in fail,
                ("an invalid program was not refused", dialect, fail[:250]))
    print("both hosts: exact source and public atom calls; guards, duplicates, open values, work cuts and refusals",
          flush=True)


def fields(path):
    result = defaultdict(list)
    for line in path.read_text().splitlines():
        if line.strip() and not line.startswith("--"):
            key, value = line.split(" ", 1)
            result[key].append(value)
    return result


def lcons(terms, tail="LNil"):
    for term in reversed(list(terms)):
        tail = f"(LCons {term} {tail})"
    return tail


def fixture_form(path):
    f = fields(path)
    module, = f["module"]
    path_text = q(str(path.parent / module))
    if path.suffix == ".checks":
        return f'(tcalc:gslt-checks {path_text} "")'
    obs, = f["observe"]
    if f["under"]:
        prefix = f"tcalc:gslt-observe-under {f['under'][0]} {obs}"
    elif f["policy"]:
        prefix = f"tcalc:gslt-observe-policy {obs}"
    else:
        prefix = f"tcalc:gslt-observe {obs}"
    supply = lcons(map(q, f["supply"]))
    relations = []
    for entry in f["relation"]:
        head, values = entry.split(" ", 1)
        relations.append(f"({q(head)} {lcons(map(q, values.split(' ; ')))})")
    relations = lcons((f"(allocate {q(r)})" for r in reversed(f["allocate"])), lcons(relations))
    return f'({prefix} {path_text} "" {supply} {q(f["sort"][0])} {q(f["start"][0])} {relations})'


def check_fixtures(binary, library, fixtures, all_observers, jobs, timeout):
    paths = sorted([*fixtures.glob("*.checks"), *fixtures.glob("*.observe")])
    selected = paths if all_observers else [p for p in paths if p.stem in FIXTURES]
    require(bool(selected) and (all_observers or {p.stem for p in selected} == set(FIXTURES)),
            "missing authored observation or check fixture")

    def run(case):
        dialect, path = case
        expected = path.with_suffix(".expected").read_text().rstrip("\n")
        got = run_metta(binary, dialect, library, fixture_form(path), timeout=timeout)
        require(got == expected, ("authored observation changed", dialect, path.stem, expected[:350], got[:350]))
        print(f"{dialect}: {path.stem}", flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(run, ((d, p) for p in selected for d in DIALECTS)))
    print(f"{len(selected)} authored checks/observers passed in each dialect", flush=True)


def check_counterexamples(binary, original, library, legacy, timeout):
    module = q(str(ROOT / "ObserverChecks.module"))
    for theory, witness in (("Unjoined", "(unjoined (pair "),
                            ("Uncovered", '(uncovered (overlap "OnlyWrapped" ')):
        call = f'(tcalc:gslt-checks {module} {q(theory)})'
        expected = run_metta(original, "petta", legacy, call, timeout=timeout)
        require(witness in expected, ("authored negative did not separate", theory, expected[:300]))
        for dialect in DIALECTS:
            got = run_metta(binary, dialect, library, call, timeout=timeout)
            require(got == expected, ("negative check changed", dialect, theory, got[:300]))
        print(f"both hosts: {theory} reports its authored witness", flush=True)


def check_clock_artifact(binary, original, library, legacy, fixtures, work, timeout):
    module = q(str(fixtures / "Clock.module"))
    one, four = q('"One"'), q('"Four"')
    args = f'(observe (target (term {four})) (depth 2)) {module} "" LNil "Time" {one} LNil'
    expected = write(original, "petta", legacy, "tcalc:gslt-observe-write",
                     args, work / "canonical-legacy.tcalc", timeout=timeout)
    for dialect in DIALECTS:
        file = work / f"canonical-{dialect}.tcalc"
        actual = write(binary, dialect, library, "tcalc:gslt-observe-write", args, file, timeout=timeout)
        require(actual == expected and ("hitAny",) in outcome(binary, file),
                ("default representative writer changed the program", dialect))
    print(f"default representative artifact: exact {len(expected)} bytes and target witness", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("original", type=Path)
    parser.add_argument("--library", type=Path, required=True, help="corrected tcalc_gslt_observe entry file")
    parser.add_argument("--legacy-library", type=Path, required=True, help="known working PeTTa observer entry file")
    parser.add_argument("--fixtures", type=Path, required=True, help="CeTTa's tests/tcalc/modules/gslt directory")
    parser.add_argument("--work-dir", type=Path, required=True, help="existing work directory")
    parser.add_argument("--all-observers", action="store_true", help="check the complete .checks/.observe corpus")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--fixture-timeout", type=float, help="optional process timeout for authored fixtures")
    opts = parser.parse_args()
    candidate, original, library, legacy, fixtures, work = (
        path.resolve(strict=True) for path in (opts.candidate, opts.original, opts.library,
                                               opts.legacy_library, opts.fixtures, opts.work_dir)
    )
    call_controls(candidate, original, library, legacy)
    with TemporaryDirectory(prefix="authored-source-", dir=work) as scratch:
        check_clock_artifact(candidate, original, library, legacy, fixtures, Path(scratch), opts.fixture_timeout)
    check_counterexamples(candidate, original, library, legacy, opts.fixture_timeout)
    check_fixtures(candidate, library, fixtures, opts.all_observers, opts.jobs, opts.fixture_timeout)


if __name__ == "__main__":
    main()
