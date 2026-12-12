#!/bin/sh
# Usage: sh run-typed-transformations.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
sh "$here/build-proof.sh" "$1" "$2" typed-transformations
out=$(CDPATH= cd -- "$2" && pwd)
"$out/typed-transformations" "$here/typed-transformations-examples.tcalc" accepted > "$out/receipts.tcalc"
"$out/typed-transformations" "$here/typed-transformations-refused.tcalc" refused
python3 "$here/../typed_transformations_readback.py" "$out/receipts.tcalc" "$out"
cat "$out/receipts.tcalc"
