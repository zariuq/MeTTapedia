#!/usr/bin/env python3
"""Check a Dedukti equality proof and lower its proof bodies to Micromath."""

import argparse
import json
import re
import shutil
import struct
import subprocess
from pathlib import Path

from check_micromath_cetta import replay_wire
from check_micromath_dedukti import holds, submission, write_modules
from check_micromath_native import compile_adapter, decode
from repack_micromath import write_proof


HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parents[2] / "lean" / "mettapedia"
SYMBOLS = ("first", "second", "f", "a", "b", "truth", "falsity", "challenge")
OPERATIONS = {f"MmEquality.{name}": i for i, name in enumerate(SYMBOLS[:2])}
OPERATIONS.update({f"PointwiseWorld.{name}": i for i, name in enumerate(SYMBOLS) if i >= 2})
GOAL = (5, 7, 0, 1)
FACTS = [(3, 4, 0, 1), (5, 2, 3, 1), (6, 0, 0, 1), (7, 2, 4, 1)]
MODULE = "Mettapedia.Logic.TierZero.Adequacy.DeduktiMicromathRecipes"

NAME = r"[A-Za-z_][A-Za-z_0-9]*"
QUALIFIED = rf"{NAME}(?:\.{NAME})?"
DECLARATION = re.compile(
    rf"\s*thm\s+({NAME})\s*:\s*PointwiseRecipes\.same\s+({QUALIFIED})\s+({QUALIFIED})"
    rf"\s*:=\s*PointwiseRecipes\.(refl|sym|trans|congr)((?:\s+{QUALIFIED})*)\s*\."
)


def consume_proof(source, facts):
    """Read proof applications in the qualified fragment of Dedukti syntax."""
    text = source.read_text().strip()
    proofs = {"PointwiseWorld.grant": 0}
    definitions = {claim[0]: i for i, claim in enumerate(facts) if i > 0}
    recipes = []
    pos = 0
    while pos < len(text):
        decl = DECLARATION.match(text, pos)
        if not decl:
            raise ValueError(f"outside the pointwise proof grammar at character {pos}")
        name, left, right, method, arguments = decl.groups()
        left, right = OPERATIONS[left], OPERATIONS[right]
        args = arguments.split()
        if name in proofs:
            raise ValueError(f"duplicate proof {name}")
        if method == "refl":
            a, = map(OPERATIONS.__getitem__, args)
            recipe, endpoints = [0, a], (a, a)
        elif method == "sym":
            a, b = map(OPERATIONS.__getitem__, args[:2])
            p, = map(proofs.__getitem__, args[2:])
            recipe, endpoints = [1, a, b, p], (b, a)
        elif method == "trans":
            a, b, c = map(OPERATIONS.__getitem__, args[:3])
            p, q = map(proofs.__getitem__, args[3:])
            recipe, endpoints = [2, a, b, c, p, q], (a, c)
        else:
            f, a, b, x, y = map(OPERATIONS.__getitem__, args[:5])
            p, q = map(proofs.__getitem__, args[5:])
            recipe = [3, f, left, right, a, b, x, y, definitions[left], definitions[right], p, q]
            endpoints = (left, right)
        if endpoints != (left, right):
            raise ValueError(f"proof {name} has a different conclusion from its recipe")
        proofs[name] = len(facts) + len(recipes)
        recipes.append(recipe)
        pos = decl.end()
    return recipes


def write_world(directory, facts):
    def operation(index):
        name = SYMBOLS[index]
        return f"MmEquality.{name}" if index < 2 else name

    with (directory / "PointwiseWorld.dk").open("x") as out:
        for name in SYMBOLS[2:5]:
            print(f"{name} : MmEquality.Op.", file=out)
        for o, f, x, y in facts[1:]:
            operands = " ".join(map(operation, (f, x, y)))
            print(f"def {operation(o)} : MmEquality.Op := MmEquality.compose {operands}.", file=out)
        a, b, x, y = facts[0]
        if (x, y) != (0, 1):
            raise ValueError("the source grant must be pointwise equality")
        print(f"grant : PointwiseRecipes.same {operation(a)} {operation(b)}.", file=out)

    with (directory / "challenge.umd").open("xb") as out:
        out.write(b"MiMATH\x00\x04")
        out.write(struct.pack("<QQ", len(SYMBOLS) - 1, len(facts)))
        for fact in facts:
            out.write(struct.pack("<QQQQ", *fact))
        out.write(struct.pack("<QQQQ", 5, 6, 7, 0))


def run(command, *, cwd, stdin=None, expect=0, contains=None):
    result = subprocess.run(command, cwd=cwd, input=stdin, text=True, capture_output=True, timeout=120)
    output = result.stdout + result.stderr
    if result.returncode != expect or (contains and contains not in output):
        raise ValueError(f"{Path(command[0]).name} returned {result.returncode}\n{output[-2400:]}")
    return result.stdout


def readback(dk, upstream, cetta, directory):
    out = directory / "readback"
    out.mkdir()
    allowed = directory / "allowed"
    reader = compile_adapter(upstream, out / "reader")
    source = out / "source.wire"
    decode(reader, allowed / "challenge.umd", directory / "solution.ump", source)
    journal = out / "journal"
    verdict = replay_wire(cetta, source, journal)
    data = submission(source, journal)

    def write_context(path, header, slots, symbols, granted):
        if header != [7, len(FACTS), 5, 6, 7] or list(map(tuple, slots)) != FACTS:
            raise ValueError("readback selected a different snapshot")

        def symbol(i):
            return f"MmEquality.{SYMBOLS[i]}" if i < 2 else f"s{i}"

        with path.open("x") as context:
            for i in sorted(symbols):
                if i >= 2:
                    print(f"def s{i} : MmEquality.Op := PointwiseWorld.{SYMBOLS[i]}.", file=context)
            for i in granted:
                if i == 0:
                    body = "PointwiseWorld.grant"
                else:
                    args = " ".join(map(symbol, slots[i][1:]))
                    body = f"MmEquality.definition {args}"
                print(f"thm h{i} : {holds(slots[i], symbol)} := {body}.", file=context)

    for label, sliced in (("complete", False), ("root", True)):
        case = out / label
        case.mkdir()
        for file in ("MmEquality.dk", "PointwiseRecipes.dk", "PointwiseWorld.dk"):
            shutil.copyfile(allowed / file, case / file)
        if write_modules(case, data, sliced, write_context=write_context) != verdict:
            raise ValueError("readback and replay have different verdicts")
        for file in ("MmEquality.dk", "PointwiseRecipes.dk", "PointwiseWorld.dk", "Challenge.dk", "Solution.dk"):
            run([dk, "check", "-e", file], cwd=case)
    support = json.loads((out / "root/support.json").read_text())
    if support["snapshot_slots"] != [0, 1, 3] or support["uses_unset"]:
        raise ValueError("readback changed the proof's source dependencies")
    print("Transform replay and stock Dedukti readback accepted the same claim under the original grant")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dk", type=lambda path: Path(path).resolve())
    parser.add_argument("upstream", type=lambda path: Path(path).resolve(),
                        help="stock MiMATH source tree with check-solution built")
    parser.add_argument("cetta", type=lambda path: Path(path).resolve())
    parser.add_argument("out", type=lambda path: Path(path).resolve(), help="new output directory")
    args = parser.parse_args()
    args.out.mkdir()
    stock = args.upstream / "check-solution"
    run(["lake", "build", MODULE], cwd=LEAN_ROOT)
    lower = ["lake", "env", "lean", "--run", HERE / "PointwiseLower.lean"]

    for label, facts, expected in (
        ("allowed", FACTS, 0), ("changed-grant", [(3, 3, 0, 1), *FACTS[1:]], 255),
    ):
        case = args.out / label
        case.mkdir()
        for file in ("MmEquality.dk", "PointwiseRecipes.dk", "PointwiseExample.dk"):
            shutil.copyfile(HERE / file, case / file)
        write_world(case, facts)
        for file in ("MmEquality.dk", "PointwiseRecipes.dk", "PointwiseWorld.dk"):
            run([args.dk, "check", "-e", file], cwd=case)
        run([args.dk, "check", "-e", "PointwiseExample.dk"], cwd=case, expect=expected)
        recipes = consume_proof(case / "PointwiseExample.dk", facts)
        request = json.dumps({"facts": facts, "recipes": recipes, "goal": GOAL})
        if expected == 0:
            code = json.loads(run(lower, cwd=LEAN_ROOT, stdin=request))
            if not any(step[0] == 6 and step[1] == step[-2] for step in code):
                raise ValueError("repeated proof premise was changed")
            proof = args.out / "solution.ump"
            proof.write_bytes(write_proof(b"MiPROOF\x01", [(op, args) for op, *args in code]))
            run([stock, case / "challenge.umd", proof], cwd=case, contains="challenge proven")
            print(f"Dedukti to Micromath, {len(recipes)} recipe nodes -> {len(code)} native commands, {proof.stat().st_size} bytes")
        else:
            run(lower, cwd=LEAN_ROOT, stdin=request, expect=1, contains="missing or changed premise")
            run([stock, case / "challenge.umd", args.out / "solution.ump"], cwd=case,
                expect=1, contains="invalid solution")
            print("Changed grant refused by Dedukti, the recipe compiler, and stock Micromath")
    readback(args.dk, args.upstream, args.cetta, args.out)


if __name__ == "__main__":
    main()
