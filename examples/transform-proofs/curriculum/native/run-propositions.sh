#!/bin/sh
# Usage: sh run-propositions.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
sh "$here/build-proof.sh" "$1" "$2" propositions
out=$(CDPATH= cd -- "$2" && pwd)
cd "$here/.."
for rung in 04 06 11 20; do
    "$out/propositions" "$rung"-*.tcalc > "$out/$rung.tcalc"
done
python3 - "$out" <<'PY'
from pathlib import Path
import sys
import tempfile

from lesson import HERE, roots, source_forms
from logic_source import readback
from sources import run

out = Path(sys.argv[1])
session = Path(tempfile.mkdtemp(prefix="readback-", dir=out))
for rung in ("04", "06", "11", "20"):
    folder = session / rung
    folder.mkdir()
    source, = HERE.glob(f"{rung}-*.tcalc")
    authored = source_forms(source)
    _, name, goal, proof = next(f for f in authored if f[0] == "claim")
    facts = source_forms(out / f"{rung}.tcalc")
    assert roots(facts)[name] == (goal, proof)
    props = [f[1] for f in authored if f[0] == "prop"]
    readback(folder, [*props, "Other"], goal, proof, ("implies", goal[1], "Other"), facts)
    if rung == "06":
        constructor, kind, _, left, right = roots(facts)["side"][1]
        assert (constructor, kind) == ("case", "sumbool")
        path = folder / "Restriction.v"
        path.write_text(f"""Definition ret (P Q : Prop) (h : {{P}}+{{Q}}) : nat :=
 match h with left _ => {left} | right _ => {right} end.
Fail Definition bad (P Q : Prop) (h : P \\/ Q) : nat :=
 match h with or_introl _ => {left} | or_intror _ => {right} end.
""")
        run(["rocq", "c", path], folder)
    print(f"{rung} checked in Transform and read back in six source systems.")
PY
