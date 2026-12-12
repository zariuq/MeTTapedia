#!/usr/bin/env python3
"""Replay an interleaved HOL binder proof retrieved from a live CeTTa Space."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from hol_sequent_identity import read_sexpr

HERE = Path(__file__).resolve().parent


def fixture(change):
    rows = []
    counts = dict(syntax=0, sequent=0, assertion=0, proof=0)

    def put(space, *fields):
        index = counts[space]
        counts[space] += 1
        rows.append([str(field) for field in fields])
        return index

    def term(tag, *args):
        return put("syntax", tag, *args)

    def sequent(conclusion, *hypotheses):
        return put("sequent", "sequent", conclusion, *hypotheses)

    def assertion(statement, *support):
        return put("assertion", "assertion", statement, *support)

    def proof(output, opcode, *args):
        position = counts["proof"]
        origin = "changed" if change == "different origin" and position == 2 else "binder"
        return put("proof", "proof", origin, position, output, opcode, *args)

    root = term("scope")
    bool_type = term("tyapp", term("op", "bool"))
    arrow = term("op", "arrow")
    fn_type = term("tyapp", arrow, bool_type, bool_type)
    eq_symbol = term("symbol", "equality")
    eq_constants = {}

    def equality(ty, left, right):
        if ty not in eq_constants:
            codomain = term("tyapp", arrow, ty, bool_type)
            schema = term("tyapp", arrow, ty, codomain)
            eq_constants[ty] = term("term-constant", root, eq_symbol, schema)
        return term("apply", term("apply", eq_constants[ty], left), right)

    e = term("free", "J" if change == "different grant" else "E", root, fn_type)
    f = term("free", "F", root, fn_type)
    g = term("free", "H" if change == "different theorem" else "G", root, fn_type)
    p = term("free", "p", root, bool_type)
    q = term("free", "q", root, bool_type)
    ef = equality(fn_type, e, f)
    fg = equality(fn_type, f, g)
    eg = equality(fn_type, e, g)

    grant = sequent(ef)
    axiom = proof(assertion(grant, grant), "AXIOM", grant)
    assumption = proof(assertion(sequent(fg, fg)), "ASSUME", fg)
    trans = proof(assertion(sequent(eg, fg), grant), "TRANS", axiom, assumption)
    p_equals_p = assertion(sequent(equality(bool_type, p, p)))
    rp = proof(p_equals_p, "REFL", p)
    rq = proof(assertion(sequent(equality(bool_type, q, q))), "REFL", q)
    repeated = proof(p_equals_p, "TRANS", rp, rp)
    applied = equality(bool_type, term("apply", e, p), term("apply", g, p))
    app = proof(assertion(sequent(applied, fg), grant), "MK_COMB", trans,
                rq if change == "wrong proof" else repeated)

    scope = term("binder", root, bool_type)
    sibling = term("binder", root, bool_type)

    def body(local, function):
        variable = term("bound", local, local)
        return term("apply", term("weaken", local, function), variable)

    left_body = body(scope, e)
    right_body = body(scope, g)
    other_body = body(sibling, g)
    left = term("lambda", scope, left_body)
    right = term("lambda", scope, other_body if change == "wrong binder" else right_body)
    eq = equality(fn_type, left, right)
    statement = sequent(eq) if change == "lost hypothesis" else sequent(eq, fg)
    result = assertion(statement) if change == "lost support" else assertion(statement, grant)
    last = proof(result, "ABS", "p", bool_type, app)
    rows.append(["deliver", str(last)])
    return rows


def exchange(cetta, samples, directory):
    # A single Space holds the complete rows of every sample. Reversed physical
    # insertion order forces recovery to respect the transmitted occurrence IDs.
    statements = []
    for case, rows in samples.items():
        for address, row in reversed(list(enumerate(rows))):
            fields = " ".join(json.dumps(value) for value in row)
            statements.append(f"(typed-hol-row {json.dumps(case)} {address} ({fields}))")
    statements.append("!(match &self (typed-hol-row $case $i $fields) (returned $case $i $fields))")
    program = directory / "binder-space.metta"
    program.write_text("\n".join(statements) + "\n")
    output = subprocess.run([cetta, "--lang", "petta", program], check=True,
                            capture_output=True, text=True).stdout
    received = {key: {} for key in samples}
    for line in output.splitlines():
        tag, case, raw_number, fields = read_sexpr(line)
        number = int(raw_number)
        if (tag != "returned" or case not in received or str(number) != raw_number or
                number in received[case] or not isinstance(fields, list) or
                not all(isinstance(word, str) for word in fields)):
            raise ValueError(f"unrecognized or duplicate returned occurrence: {line}")
        received[case][number] = fields
    paths = []
    for index, (case, rows) in enumerate(samples.items()):
        table = received[case]
        if set(table) != set(range(len(rows))):
            raise ValueError(f"incomplete occurrence table for {case}")
        path = directory / f"case-{index}.json"
        path.write_text(json.dumps([table[i] for i in range(len(rows))]))
        paths.append(path)
    return paths


def run(cetta, directory):
    outcomes = {
        "original": "accepted",
        "wrong binder": "refused syntax",
        "wrong proof": "refused proof",
        "lost hypothesis": "refused proof",
        "lost support": "refused proof",
        "different theorem": "refused pinned theorem",
        "different grant": "refused proof",
        "different origin": "refused pinned proof occurrences",
    }
    samples = {case: fixture(case) for case in outcomes}
    paths = exchange(cetta, samples, directory)
    project = HERE.parents[2] / "lean/mettapedia"
    receiver = subprocess.run(["lake", "env", "lean", "--run", HERE / "HOLBinderSpace.lean", *paths],
                              cwd=project, capture_output=True, text=True)
    if receiver.returncode:
        raise RuntimeError(f"binder receiver failed\n{receiver.stdout}{receiver.stderr}")
    output = receiver.stdout.splitlines()
    expected = [f"{backend} {result}" for result in outcomes.values() for backend in ("dag", "flat", "frames")]
    if output != expected:
        raise ValueError(f"unexpected registered replay verdicts\nexpected {expected!r}\nreceived {output!r}")
    for case, result in outcomes.items():
        print(f"{case}: {len(samples[case])} returned occurrences, dag/flat/frames {result}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", default=os.environ.get("CETTA") or shutil.which("cetta"))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if not args.cetta:
        parser.error("supply the CeTTa executable with --cetta")
    cetta = Path(args.cetta).resolve()
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        run(cetta, args.out.resolve())
    else:
        with tempfile.TemporaryDirectory() as work:
            run(cetta, Path(work))


if __name__ == "__main__":
    main()
