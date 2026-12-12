#!/bin/sh
# Usage: sh run-program-evaluation.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
sh "$here/build-proof.sh" "$1" "$2" program-evaluation
out=$(CDPATH= cd -- "$2" && pwd)
cd "$here/.."
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess
import sys
import tempfile

from lesson import HERE, display, source_forms
from program_check import readback


out = Path(sys.argv[1])
session = Path(tempfile.mkdtemp(prefix="readback-", dir=out))
source = HERE / "38-program-evaluation.tcalc"
authored = source_forms(source)
programs = {f[1]: f for f in authored if f[0] == "program"}
claims = [f for f in authored if f[0] == "show"]


def execute(path, verdict):
    written = path.with_suffix(".evidence.tcalc")
    with written.open("w") as stream:
        subprocess.run([out / "program-evaluation", path, verdict], stdout=stream, check=True)
    return source_forms(written)


def exercise(label, program, claim, verdict):
    path = session / f"{label}.tcalc"
    path.write_text("\n".join(map(display, (program, claim))) + "\n")
    return execute(path, verdict)


original = session / "original.tcalc"
original.write_text(source.read_text())
receipts = execute(original, "accepted")
assert len(receipts) == len(claims)
for claim, receipt in zip(claims, receipts, strict=True):
    _, name, goal, _ = claim
    _, program, _, end = goal
    program = programs[program]
    match receipt:
        case ("proved", published, ("certified", statement, witness)):
            assert published == name and statement == goal
        case _:
            raise ValueError(f"Unexpected execution receipt {receipt!r}")
    wrong = (*goal[:-1], (*end[:-1], "0"))
    assert exercise(name + "-expanded", program, (*claim[:-1], witness), "accepted") == (receipt,)
    assert not exercise(name + "-wrong-store", program, ("show", name, wrong, "run"), "refused")
    readback(session, name, program[2], goal, witness, wrong)
    if program[2][0] == "if":
        alternate = (*program[:2], ("if", ("le", "5", ("get", "0")), *program[2][2:]))
        alternate_proof, = exercise("false-branch", alternate, ("show", name, wrong, "run"), "accepted")
        alternate_witness = alternate_proof[-1][-1]
        assert alternate_witness[0] == "if-false"
        readback(session, name, alternate[2], wrong, alternate_witness, goal, original_statement=False)
        unreachable = (*program[:2], (*program[2][:3], ("assign", ("get", "0"), "0")))
        assert not exercise("bad-untaken-branch", unreachable, claim, "refused")

print("38 checked both exact Rocq statements and the alternate guard on both Transform paths.")
PY
