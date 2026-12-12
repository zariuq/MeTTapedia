#!/bin/sh
# Usage: sh run-formula-cache.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
workspace=$(CDPATH= cd -- "$here/../../../../.." && pwd)
ref=$workspace/tcalc/reference
mkdir -p "$2"
out=$(CDPATH= cd -- "$2" && pwd)
source=$here/propositions.tcalc
sha256sum -- "$1" "$source" "$here/check_formula_cache.c" \
    "$ref"/tcalc_calls.[ch] "$ref"/tcalc_premises.[ch] "$ref"/tcalc_ref.[ch] \
    "$ref"/tcalc_engine.[ch] "$ref"/tcalc_nat.[ch] > "$out/formula-cache-inputs.sha256"
python3 - "$source" "$out" <<'PY'
from pathlib import Path
import sys

source, output = map(Path, sys.argv[1:])
program = source.read_text()
prefix = '(prefix "lesson_propositions_")'
assert program.count(prefix) == 1
changes = {
    "base": "",
    "irrelevant": "(infer builtin-lookup --- (lookup builtin-env truth-name Truth))\n",
    "matching": "(infer truth-formula --- (formula Truth))\n",
}
for case, rule in changes.items():
    text = program.replace(prefix, f'(prefix "memo_{case}_")')
    (output / f"formula-cache-{case}.tcalc").write_text(text + "\n" + rule)
PY
for case in base irrelevant matching; do
    "$1" --tcalc-paper "$out/formula-cache-$case.tcalc" \
        --emit-reference "$out/formula-cache-$case.c"
done
objects=$out/formula-cache-reference
make -s -C "$ref" BUILD="$objects" "$objects/tcalc_engine.o" "$objects/test_calls"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -D_GNU_SOURCE -I"$ref" \
    "$here/check_formula_cache.c" "$out/formula-cache-base.c" \
    "$out/formula-cache-irrelevant.c" "$out/formula-cache-matching.c" \
    "$ref/tcalc_calls.c" "$ref/tcalc_premises.c" "$ref/tcalc_nat.c" \
    "$objects"/tcalc_*.o -lgmp -o "$out/check-formula-cache"
"$out/check-formula-cache"
sha256sum -c "$out/formula-cache-inputs.sha256" >/dev/null
