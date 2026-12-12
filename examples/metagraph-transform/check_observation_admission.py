#!/usr/bin/env python3
"""Reusing an admitted policy must not change a search or admit a refusal."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_authored_he_writer import DIALECTS, q, run_metta
from check_authored_scoped_dock import ROOT
from check_authored_source_observer import check_clock_artifact, fixture_form
from check_equation_emission_vectors import require


def check_choices(binary, library, baseline, fixtures, timeout):
    examples = []
    for case in ("observe_default_policy_admitted", "observe_default_policy_refused",
                 "observe_default_no_fuel"):
        path = fixtures / (case + ".observe")
        examples.append((case, fixture_form(path), path.with_suffix(".expected").read_text().rstrip("\n")))
    module = q(str(ROOT / "ObserverChecks.module"))
    term, start = q('"B"'), q('"Wrap"("A")')
    request = (f'(tcalc:gslt-observe-policy (observe (target (term {term})) (search canonical) (fuel 100)) '
               f'{module} THEORY LNil "Time" {start} LNil)')
    for dialect in DIALECTS:
        for label, call, expected in examples:
            got = run_metta(binary, dialect, library, call, timeout=timeout)
            require(got == expected, (dialect, label, expected[:250], got[:250]))
        for theory, reason in (("Unjoined", "unjoinable"), ("Uncovered", "uncovered")):
            call = request.replace("THEORY", q(theory))
            expected = run_metta(binary, dialect, baseline, call, timeout=timeout)
            actual = run_metta(binary, dialect, library, call, timeout=timeout)
            require(expected.startswith("(tcalc:gslt-refused ") and f"(refusal {reason} " in expected,
                    (dialect, theory, "did not reach the expected gate", expected[:250]))
            require(actual == expected, (dialect, theory, expected[:250], actual[:250]))
        print(f"{dialect}: default admission, raw fallback and explicit canonical refusal agree", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--library", type=Path, required=True, help="observer with admission reuse")
    parser.add_argument("--baseline-library", type=Path, required=True, help="observer that checks again")
    parser.add_argument("--fixtures", type=Path, required=True, help="CeTTa's tests/tcalc/modules/gslt directory")
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--fixture-timeout", type=float)
    args = parser.parse_args()
    binary, library, baseline, fixtures, work = (
        p.resolve(strict=True) for p in (args.binary, args.library, args.baseline_library, args.fixtures, args.work_dir)
    )
    with TemporaryDirectory(prefix="observation-admission-", dir=work) as path:
        check_clock_artifact(binary, binary, library, baseline, fixtures, Path(path), args.fixture_timeout)
    check_choices(binary, library, baseline, fixtures, args.fixture_timeout)


if __name__ == "__main__":
    main()
