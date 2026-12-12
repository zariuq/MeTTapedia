#!/bin/sh
# Usage: sh run-sharing.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
sh "$here/build-proof.sh" "$1" "$2" equality
out=$(CDPATH= cd -- "$2" && pwd)
"$out/equality" "$here/../35-shared-equality.tcalc" > "$out/shared.tcalc"
cd "$here/.."
python3 - "$out" <<'PY'
from pathlib import Path
import sys

from further_check import shared_readback
from lesson import HERE, source_forms

out = Path(sys.argv[1])
data = source_forms(HERE / "35-shared-equality.tcalc")
proofs = {}
for _, name, (_, goal, witness) in source_forms(out / "shared.tcalc"):
    if witness[0] == "trans":
        _, left, right = witness
        witness = ("trans", left[1], right[1])
    proofs[name] = (goal, witness)
wanted = {
    name: (goal, ("refl", goal[1]) if method == "refl" else method)
    for _, name, goal, method in (atom for atom in data if atom[0] == "prove")
}
assert proofs == wanted
shared_readback(data, proofs, out)
print("Both citations share one checked parent. Stock MM0 checks the exact original MMB bytes.")
PY
