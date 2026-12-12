#!/usr/bin/env python3
"""Compare a nested publication and its fresh equation uses on native engines."""

import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_equation_emission_vectors import parse, require


FIXTURE = Path(__file__).with_name("nested-bag-equation-application.metta")
HE = "evaluator.he-equation-visit"
ORDINARY = "evaluator.petta-ordinary-opening"
COMPILED = "evaluator.petta-compiled-origin"
BACKENDS = ("native", "native-candidate-exact")
EFFECTS = [("entered", "left"), ("entered", "right"), ("entered", "right")]


def bag(children):
    return ("bag", *(("slot", value) for value in children))


def scene(children):
    return ("scene", bag(children), ("spare", "intact"))


def paths(children, label):
    return tuple(
        (scene(children), ("1", str(i)))
        for i, value in enumerate(children, 1)
        if value == label
    )


def expected(dialect):
    before = ("left", "right", "right")
    moved = (before[1], before[0], before[2])
    edited = ("replaced", *moved[1:])
    copies = ("same", "same")
    setup = [()] * 7 if dialect == "he" else ["true"] * 5
    setup_duplicates = [(), ()] if dialect == "he" else ["true"]
    return [
        *setup,
        ("left-answer",),
        paths(before, "right"),
        (bag(moved),),
        ("right-answer", "right-answer"),
        paths(moved, "right"),
        (),
        (scene(moved),),
        (bag(edited),),
        paths(edited, "left"),
        *setup_duplicates,
        (bag(copies),),
        paths(copies, "same"),
    ]


def clean_environment():
    return {
        key: value
        for key, value in os.environ.items()
        if key not in {
            "CETTA_CHECK", "CETTA_CHECK_REPORT", "HE_EQUATION_CHECK_FAULT",
            "CETTA_HE_MATCH_DECISION", "CETTA_PETTA_MATCH_DECISION",
            "CETTA_OPEN_EQUATIONS_REFERENCE",
        } and not (key.startswith("CETTA_PETTA_") and
                   key.endswith(("_TRACE", "_FAULT", "_EVENTS")))
    }


def observations(stdout, dialect, effect_head):
    effects, answers = [], []
    for line in stdout.splitlines():
        if line.startswith(f"({effect_head} "):
            effects.append(parse(line))
        else:
            if dialect == "he":
                require(line.startswith("[") and line.endswith("]"), ("HE answer", line))
                line = line[1:-1]
            answers.append(parse(line))
    return effects, answers


def validate(stdout, dialect):
    effects, answers = observations(stdout, dialect, "entered")
    require(effects == EFFECTS, ("wrong authored effects", dialect, effects))
    require(answers == expected(dialect), ("wrong positioned result", dialect, answers))


def capture(binary, dialect, backend, fixture, *, routes=(), report=None, planner=None):
    env = clean_environment()
    opts = ["--lang", dialect, "--profile", "extended", "--space-engine", backend]
    if planner is not None:
        env["CETTA_HE_MATCH_DECISION"] = planner
    if routes:
        opts += ["--check", ",".join(f"{route}=checked" for route in routes)]
        env["CETTA_CHECK_REPORT"] = str(report)
    result = subprocess.run(
        [binary, *opts, fixture.resolve(strict=True)],
        env=env, capture_output=True, text=True, timeout=30,
    )
    require(not result.returncode and not result.stderr,
            (dialect, backend, routes, result.returncode, result.stderr))
    return result.stdout


def run(binary, dialect, backend, **options):
    stdout = capture(binary, dialect, backend, FIXTURE, **options)
    validate(stdout, dialect)
    return stdout


def check_report(report, routes):
    begin, *entries = (parse(line) for line in report.read_text().splitlines())
    require(begin == ("check-run", *((route, "checked") for route in routes)),
            ("wrong observer configuration", begin))
    counts = Counter()
    for tag, route, point, verdict, *rest in entries:
        require(tag == "check" and route in routes, ("unexpected observer", tag, route))
        key = (route, point, verdict, *rest[:-1])
        require(key not in counts, ("duplicate counter", key))
        require(verdict in {"agree", "disagree", "not-covered"}, ("unknown verdict", key))
        counts[key] = int(rest[-1])
        require(counts[key] >= 0 and not (verdict == "disagree" and counts[key]),
                ("native origin disagreed", key, counts[key]))
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--checked", type=Path, help="configured private checked-equation binary")
    parser.add_argument("--scratch", type=Path, help="existing directory for transient observer reports")
    args = parser.parse_args()
    if args.checked and not args.scratch:
        parser.error("--checked requires --scratch")
    binary = args.binary.absolute()
    before = {(d, b): run(binary, d, b) for d in ("he", "petta") for b in BACKENDS}
    print("Both dialects and backends: nested edits, fresh selection, duplicate paths and effects.")
    if not args.checked:
        return
    with TemporaryDirectory(prefix="nested-equation-", dir=args.scratch) as out:
        path = Path(out)
        for backend in BACKENDS:
            for planner in (None, "linear", "off"):
                rep = path / f"he-{backend}-{planner}"
                got = run(args.checked.absolute(), "he", backend,
                          routes=(HE,), report=rep, planner=planner)
                require(got == before["he", backend], ("HE checking changed output", backend, planner))
                counts = check_report(rep, (HE,))
                require(counts[HE, "complete", "agree"] == 2 and
                        counts[HE, "planned-offer", "agree"] == (0 if planner == "off" else 3),
                        ("HE fresh equation calls were not checked", backend, planner, counts))
                outside = sum(n for k, n in counts.items() if k[2] == "not-covered")
                print(f"HE/{backend}/{planner or 'default'}: 2 visits checked, "
                      f"{counts[HE, 'planned-offer', 'agree']} planned offers, {outside} uncovered.")
            rep = path / f"petta-{backend}"
            got = run(args.checked.absolute(), "petta", backend,
                      routes=(ORDINARY, COMPILED), report=rep)
            require(got == before["petta", backend], ("PeTTa checking changed output", backend))
            counts = check_report(rep, (ORDINARY, COMPILED))
            require(all(counts[ORDINARY, point, "agree"] == 2
                        for point in ("word", "source", "head", "image")) and
                    counts[COMPILED, "activation", "agree"] > 0 and
                    counts[COMPILED, "loan", "agree"] > 0,
                    ("PeTTa original openings or activations not checked", backend, counts))
            outside = sum(n for k, n in counts.items() if k[2] == "not-covered")
            print(f"PeTTa/{backend}: 2 original opening words, "
                  f"{counts[COMPILED, 'activation', 'agree']} activations, "
                  f"{counts[COMPILED, 'loan', 'agree']} loans, {outside} uncovered.")


if __name__ == "__main__":
    main()
