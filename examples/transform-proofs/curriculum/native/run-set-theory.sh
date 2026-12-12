#!/bin/sh
# Usage: sh run-set-theory.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
sh "$here/build-proof.sh" "$1" "$2" set-theory
out=$(CDPATH= cd -- "$2" && pwd)
cd "$here/.."
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess
import sys

from lesson import HERE, display, source_forms
from set_check import readback_expanded


work = Path(sys.argv[1])
source_cases = {
    27: (3, (), ("in", "e", "X")),
    28: (4, ("set_ext",), ("in", "X", "X")),
    29: (5, ("UnivOf_In", "UnivOf_Power"), ("in", "N", ("power", "N"))),
    30: (6, ("SingI", "binunionI1"), ("in", "y", ("union", ("single", "x"), ("single", "y")))),
    31: (7, ("ReplI",), ("in", "x", ("repl", "A", "F"))),
    33: (6, ("Eps_i_ax",), ("P", "x")),
}

for lesson, (chapter, grants, wrong) in source_cases.items():
    path, = HERE.glob(f"{lesson:02}-*.tcalc")
    *ctx, claim = source_forms(path)
    _, name, goal, proof = claim
    functions = {var for tag, var, ty in ctx if tag == "given" and ty in ("Map", "Predicate")}
    folder = work / str(lesson)
    folder.mkdir(exist_ok=True)

    def apply_heads(tree):
        if isinstance(tree, str):
            return tree
        head, *args = tree
        fields = tuple(map(apply_heads, args))
        return ("ap", head, *fields) if head in functions else (head, *fields)

    def execute(filename, goal, authority, verdict):
        program = folder / f"{filename}.tcalc"
        program.write_text("\n".join(map(display, [
            *(apply_heads(t) for t in ctx), ("show", name, apply_heads(goal), proof),
        ])) + "\n")
        receipt = folder / f"{filename}.receipt"
        with receipt.open("w") as stream:
            subprocess.run([work / "set-theory", program, verdict, *authority],
                           stdout=stream, check=True)
        return source_forms(receipt)

    [(tag, published, (kind, actual, witness))] = execute("proof", goal, grants, "accepted")
    assert (tag, published, kind, actual) == ("proved", name, "certified", apply_heads(goal))
    for grant in grants:
        assert not execute(f"without-{grant}", goal, tuple(g for g in grants if g != grant), "refused")
    assert not execute("wrong", wrong, grants, "refused")
    filtered = [apply_heads(t) for t in ctx]
    readback_expanded(chapter, witness, actual, filtered, folder, True)
    readback_expanded(chapter, witness, apply_heads(wrong), filtered, folder, False)
    print(f"{lesson:02} {display(witness)}")
PY
