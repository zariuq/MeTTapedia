#!/bin/sh
# Usage: sh run-computation.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
sh "$here/build-proof.sh" "$1" "$2" computation
out=$(CDPATH= cd -- "$2" && pwd)
cd "$here/.."
for rung in 03 05 07 08 32; do
    "$out/computation" "$rung"-*.tcalc > "$out/$rung.tcalc"
done
python3 - "$out" <<'PY'
from pathlib import Path
import sys
import tempfile

from lesson import HERE, source_forms
from data_check import readback
from structural_source import replay


def notation(term):
    if term == "zero":
        return "0"
    if isinstance(term, str):
        return term
    op, *args = term
    if op == "bit":
        return str(2 * int(notation(args[1])) + (args[0] == "true"))
    return (op, *(notation(arg) for arg in args))


out = Path(sys.argv[1])
session = Path(tempfile.mkdtemp(prefix="readback-", dir=out))
for rung in ("03", "05", "07", "08", "32"):
    source, = HERE.glob(f"{rung}-*.tcalc")
    authored = source_forms(source)
    _, name, goal, _ = next(f for f in authored if f[0] == "prove")
    context = {f[1]: f[2] for f in authored if f[0] == "given"}
    (_, published, checked, proof), evidence = source_forms(out / f"{rung}.tcalc")
    assert published == name and notation(checked) == goal
    folder = session / rung
    folder.mkdir()
    if rung in ("03", "05", "32"):
        assert evidence[0] == ("cases" if context else "common")
        replay(folder, goal, proof, context)
        wrong = ("=", goal[1], ("not", "b") if context else "5")
        replay(folder, wrong, proof, context, False)
    else:
        assert evidence[0] == ("witness-check" if rung == "07" else "index-check")
        proof = notation(proof)
        wrong = ("sigma", *goal[1:3], ("=", goal[3][1], "5")) if rung == "07" else ("even", "5")
        readback(folder, goal, proof, True)
        readback(folder, wrong, proof, False)
    print(f"{rung} checked in Transform and read back in Lean, Rocq and Agda.")
PY
