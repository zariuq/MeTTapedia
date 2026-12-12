#!/usr/bin/env python3
"""Check retained equation alternatives and that first demand skips unused bodies."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_equation_emission_vectors import require
from check_nested_bag_equation_application import (
    BACKENDS, COMPILED, HE, ORDINARY, capture, check_report, observations, scene,
)


NESTED = Path(__file__).with_name("nested-bag-equation-retry.metta")
MINIMAL = Path(__file__).with_name("once-equation-effect-prefix.metta")
ERROR_PREFIX = Path(__file__).with_name("once-he-error-prefix.metta")
FULL_EFFECTS = [("ran", "first-right"), ("ran", "second-right", "left"), ("ran", "fresh-left")]
FIRST_EFFECTS = [("ran", "first-right"), ("ran", "fresh-left")]
ERROR_EFFECTS = [("ran", "error-prefix"), ("ran", "success"),
                 ("ran", "first-error"), ("ran", "later-error")]
ERROR_ANSWERS = [("recovered",), (("Error", ("/", "17", "0"), "DivisionByZero"),)]


def expected(dialect):
    setup = [()] * 3 if dialect == "he" else ["true"] * 2
    left = ("left", "right", "right")
    right = ("bag", ("slot", "right"), ("slot", "left"), ("slot", "right"))
    return [
        *setup,
        ("first-right", ("second-right", "left")),
        (scene(left),),
        ("fresh-left",),
        (right,),
        ("first-right",),
        (scene(left),),
        ("fresh-left",),
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--checked", type=Path, help="configured private checked-equation binary")
    parser.add_argument("--scratch", type=Path, help="existing directory for transient observer reports")
    args = parser.parse_args()
    if args.checked and not args.scratch:
        parser.error("--checked requires --scratch")

    binary = args.binary.absolute()
    originals = {}
    failures = []
    for dialect in ("he", "petta"):
        for backend in BACKENDS:
            for planner in ((None, "off") if dialect == "he" else (None,)):
                label = (dialect, backend, planner)
                nested = capture(binary, dialect, backend, NESTED, planner=planner)
                effects, answers = observations(nested, dialect, "ran")
                require(answers == expected(dialect), ("wrong retained or fresh answer", label, answers))
                require(effects[:len(FULL_EFFECTS)] == FULL_EFFECTS,
                        ("wrong full-demand effects", label, effects))
                if effects[len(FULL_EFFECTS):] != FIRST_EFFECTS:
                    failures.append((label, "nested first-demand effects", effects[len(FULL_EFFECTS):]))
                minimal = capture(binary, dialect, backend, MINIMAL, planner=planner)
                effect_min, answer_min = observations(minimal, dialect, "ran")
                require(answer_min == [("kept",)], ("wrong first answer", label, answer_min))
                if effect_min != [("ran", "first")]:
                    failures.append((label, "direct first-demand effects", effect_min))
                originals[label] = [(NESTED, nested), (MINIMAL, minimal)]
                if dialect == "he":
                    errors = capture(binary, dialect, backend, ERROR_PREFIX, planner=planner)
                    error_effects, error_answer = observations(errors, dialect, "ran")
                    require(error_answer == ERROR_ANSWERS,
                            ("wrong preferred success or all-error fallback", label, error_answer))
                    if error_effects != ERROR_EFFECTS:
                        failures.append((label, "preferred success effects", error_effects))
                    originals[label].append((ERROR_PREFIX, errors))
    print(f"{len(originals)} configurations: retained calls and fresh calls give the expected answers.")

    if args.checked:
        with TemporaryDirectory(prefix="nested-retry-", dir=args.scratch) as out:
            for i, ((dialect, backend, planner), fixtures) in enumerate(originals.items()):
                routes = (HE,) if dialect == "he" else (ORDINARY, COMPILED)
                for fixture, want in fixtures:
                    report = Path(out) / f"{i}-{fixture.stem}"
                    got = capture(args.checked.absolute(), dialect, backend, fixture,
                                  routes=routes, report=report, planner=planner)
                    require(got == want, ("checking changed guest output", dialect, backend, fixture.name))
                    counts = check_report(report, routes)
                    checks = sum(n for k, n in counts.items() if k[2] == "agree")
                    uncovered = sum(n for k, n in counts.items() if k[2] == "not-covered")
                    print(f"{dialect}/{backend}/{planner or 'default'} {fixture.stem}: "
                          f"{checks} agreeing events, {uncovered} uncovered.")
    for label, kind, actual in failures:
        print(f"FAIL {label} {kind}: {actual}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
