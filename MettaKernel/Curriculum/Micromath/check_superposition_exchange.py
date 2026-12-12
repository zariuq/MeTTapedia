#!/usr/bin/env python3
"""Replay both interpretation routes on live Transform, then check every proof row."""

import argparse
import copy
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "HOL"))
from hol_sequent_identity import read_sexpr


def lean(*args, accept=True):
    run = subprocess.run(
        ["lake", "env", "lean", "--run", HERE / "SuperpositionExchange.lean", *args],
        check=False,
        cwd=PROJECT / "lean/mettapedia",
        text=True,
        capture_output=True,
    )
    if accept and run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    if not accept and (
        not run.returncode or "receiving proof or occurrence comparison failed" not in run.stderr
    ):
        raise RuntimeError(
            "expected rejection by the receiving checker: " + run.stdout + run.stderr
        )
    return run.stdout


def execute(cetta, directory, source, table, filename, worlds):
    # The cursor schedules the finite proof image. The same schematic rule maps every row.
    prog = ["(step one)", "(cursor 0)", f"(theory {worlds[0]} {worlds[1]})"]
    for i, row in enumerate(source):
        parents = " ".join(map(str, row["parents"]))
        symbols = " ".join(map(str, row["symbols"]))
        evidence = " ".join(map(str, row["evidence"]))
        alternatives = " ".join(map(str, row["alternatives"]))
        prog += [
            f"(next {i} {i + 1})",
            (
                f"(source {i} {row['world']} {row['origin']} {row['tag']} (parents {parents}) "
                f"(alternatives {alternatives}) (dependencies {evidence}) {symbols})"
            ),
        ]
    prog.extend(f"(map {a} {b})" for a, b in table)
    prog.append("""(rule interpret (take (cursor $i))
  (read (next $i $next) (theory $src $dst)
        (source $i $src $origin $tag $ps $choices (dependencies $a $b $c $d) $a $b $c $d)
        (map $a $w) (map $b $x) (map $c $y) (map $d $z))
  (make (cursor $next) (target $i $dst $origin $tag $ps $choices (dependencies $w $x $y $z) $w $x $y $z)))""")
    path = directory / (filename + ".tcalc")
    path.write_text("\n".join(prog) + "\n")
    output = subprocess.check_output([cetta, "--lang", "tcalc", path], text=True)
    rows = []
    outcomes = [line for line in output.splitlines() if line.startswith("(outcome ")]
    if len(outcomes) != 1 or "(finished true)" not in output:
        raise ValueError("interpretation did not finish in one store")
    for item in read_sexpr(outcomes[0])[1:]:
        if item[0] != "target":
            continue
        _, slot, world, origin, tag, parents, alternatives, evidence, *symbols = item
        if (
            parents[:1] != ["parents"]
            or evidence[:1] != ["dependencies"]
            or alternatives[:1] != ["alternatives"]
            or len(symbols) != 4
        ):
            raise ValueError("ill-formed proof row")
        rows.append(
            (
                int(slot),
                {
                    "world": int(world),
                    "evidence": list(map(int, evidence[1:])),
                    "alternatives": list(map(int, alternatives[1:])),
                    "origin": int(origin),
                    "tag": int(tag),
                    "parents": list(map(int, parents[1:])),
                    "symbols": list(map(int, symbols)),
                },
            )
        )
    rows.sort()
    if [i for i, _ in rows] != list(range(len(rows))):
        raise ValueError("out-of-order or duplicate occurrence")
    return [r for _, r in rows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cetta",
        type=Path,
        default=PROJECT.parent / "hyperon/cetta-megalodon-source-20261104/cetta",
    )
    args = parser.parse_args()
    build = subprocess.run(
        [
            "lake",
            "build",
            "Mettapedia.Languages.Micromath.SharedCheckingControls",
            "Mettapedia.Logic.TierZero.LeastProofSlice",
            "Mettapedia.Logic.TierZero.Adequacy.SuperpositionInterpretation",
        ],
        check=False,
        cwd=PROJECT / "lean/mettapedia",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if build.returncode:
        raise RuntimeError(build.stdout[-12000:])
    data = json.loads(lean("emit"))
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)

        def check(mode, rows, accept=True):
            path = directory / "submitted.json"
            path.write_text(json.dumps(rows))
            lean("check", mode, path, accept=accept)

        middle = execute(args.cetta, directory, data["source"], data["first"], "first", (0, 1))
        check("middle", middle)
        via = execute(args.cetta, directory, middle, data["second"], "second", (1, 2))
        direct = execute(args.cetta, directory, data["source"], data["direct"], "direct", (0, 2))
        check("target", via)
        check("target", direct)
        if via != direct:
            raise ValueError("the two receiving certificates differ")
        missing = execute(
            args.cetta,
            directory,
            data["source"],
            [(a, b) for a, b in data["direct"] if a != 7],
            "incomplete",
            (0, 2),
        )
        check("target", missing, False)
        altered = copy.deepcopy(via)
        altered[-1]["parents"].pop()
        check("target", altered, False)
        altered = copy.deepcopy(via)
        altered[-1]["origin"] += 1
        check("target", altered, False)
        for field in ("evidence", "alternatives", "world"):
            altered = copy.deepcopy(via)
            if field == "world":
                altered[-1][field] = 0
            else:
                altered[-1][field][0] += 1
            check("target", altered, False)
        print(
            f"PASS: both Transform routes returned the same {len(via)} checked rows; missing map, premise, provenance, scope, evidence and search-edge substitutions refused"
        )


if __name__ == "__main__":
    main()
