#!/bin/sh
# Usage: sh run-induction.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
sh "$here/build-proof.sh" "$1" "$2" induction
out=$(CDPATH= cd -- "$2" && pwd)
"$out/induction" "$here/../nd-signature.tcalc" "$here/../14-soundness.tcalc" > "$out/witness.tcalc"
cd "$here/.."
python3 - "$out" <<'PY'
from pathlib import Path
import sys

from lesson import HERE, source_forms
from meta_check import coq

work = Path(sys.argv[1])
witness, = source_forms(work / "witness.tcalc")
coq(witness, source_forms(HERE / "nd-signature.tcalc"), work)
print("Signature coverage, wrong-rule refusal and Rocq readback passed.")
PY
