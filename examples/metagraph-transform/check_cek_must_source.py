#!/usr/bin/env python3
"""Verify the shared CEK graph witness reader and its PeTTa caller."""

import argparse
from pathlib import Path
import subprocess

from check_authored_he_writer import DIALECTS, q, run_metta
from check_equation_emission_vectors import require


START = '(at nil (tc "State") (ap "Waiting" nil))'
DONE = '(at nil (tc "State") (ap "Done" (cell (ap "Answer" nil) nil)))'
NESTED = '(at nil (tc "State") (ap "Wrap" (cell (lam none (bv z)) (cell (ap "Item" nil) nil))))'


def origin(place):
    return f"(origin {place}) (seen {place}) (demand move {place})"


def edge(source, target):
    return f"(seen {target}) (demand move {target}) (answer move {source} {target}) (edge {source} {target})"


def form(body, budget, goal="any-value"):
    source = q(f"; CEK graph\n(store set) (step every) (budget {budget}) {body}")
    return f'(must:run (Prepared ignore {source}) "Done" {goal})'


def check_witnesses(binary, library):
    entry, success = origin(START), edge(START, DONE)
    graph = f"{entry} (rule later (read (seen {START})) (make {success}))"
    waiting, nested = q('"Waiting"'), q('"Wrap"(^.#0, "Item")')
    success_value = '(exact (ap "Answer" nil))'
    controls = (
        ("paid cutoff", graph, 1, "(tcalc:must pending)"),
        ("same graph paid to completion", graph, 4, "(tcalc:must yes)"),
        ("terminal distinct from a cutoff", entry, 4, f"(tcalc:must no (terminal ({waiting})))"),
        ("goal and avoiding cycle coexist", f"{entry} {success} {edge(START, START)}", 4,
         f"(tcalc:must no (cycle ({waiting}) ({waiting} {waiting})))"),
        ("binder and child spelling in the witness", origin(NESTED), 4, f"(tcalc:must no (terminal ({nested})))"),
    )
    for dialect in DIALECTS:
        for label, body, budget, expected in controls:
            answer = run_metta(binary, dialect, library, form(body, budget))
            require(answer == expected, (dialect, label, expected, answer[:350]))
        exact = run_metta(binary, dialect, library, form(graph, 4, success_value))
        require(exact == "(tcalc:must yes)", ("exact goal", dialect, exact[:350]))
        error = run_metta(binary, dialect, library, form("(", 4))
        # HE propagates a native Error; PeTTa reports the existing must-refusal.
        reason = "this list is never closed"
        refusal = "(Error " if dialect == "he" else "(tcalc:must-refused native-table "
        require(error.startswith(refusal) and reason in error, ("syntax refusal lost", dialect, error[:350]))
        print(f"{dialect}: complete, pending, terminal, cycle, scoped witness and refusal agree", flush=True)


def check_caller(binary, library_root, cetta_root, timeout):
    original = cetta_root / "tests/tcalc/modules/must/queries.metta"
    _, body = original.read_text().split("\n", 1)
    lib = library_root / "tcalc_gslt_cek_must.metta"
    script = f"!(import! &self {q(str(lib))})\n" + body
    expected = original.with_suffix(".expected").read_text().splitlines()
    result = subprocess.run([binary, "--lang", "petta", "/dev/stdin"], input=script,
                            text=True, capture_output=True, cwd=cetta_root, timeout=timeout)
    require(result.returncode == 0 and not result.stderr,
            ("CEK transcript failed", result.returncode, result.stderr[:300]))
    got = result.stdout.splitlines()
    require(len(got) == len(expected), ("CEK transcript length", len(got), len(expected)))
    for i, (actual, want) in enumerate(zip(got, expected), 1):
        require(actual == want, ("CEK transcript", i, want[:300], actual[:300]))
    print(f"PeTTa CEK must/observe: {len(expected) - 1} exact answers", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--library-root", type=Path, required=True, help="corrected lib directory")
    parser.add_argument("--cetta-root", type=Path, required=True, help="checkout with CEK fixtures")
    parser.add_argument("--fixture-timeout", type=float)
    args = parser.parse_args()
    binary, library, cetta = (p.resolve(strict=True) for p in (args.binary, args.library_root, args.cetta_root))
    check_witnesses(binary, library / "tcalc_gslt_cek_witness.metta")
    check_caller(binary, library, cetta, args.fixture_timeout)


if __name__ == "__main__":
    main()
