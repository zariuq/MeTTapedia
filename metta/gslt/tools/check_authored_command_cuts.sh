#!/bin/sh
# Arguments are the RuleC binary, CeTTa sources, reference sources and output directory.
# The Lean modules are built by the TCalcIntegration profile.
set -eu
test "$#" -eq 4
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
rulec=$(realpath "$1")
cetta=$(realpath "$2")
ref=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")

cat "$cetta/tests/rulec/returns/relational.tcalc" "$here/authored_command_batch.tcalc" > "$out/source.tcalc"
"$rulec" --tcalc-paper "$out/source.tcalc" --emit "$out/relational.c" --emit-h "$out/relational.h" \
    --emit-reference "$out/reference.c"
make -s -C "$ref" CC="${REF_CC:-cc}" BUILD="$out/engine" "$out/engine/tcalc_engine.o" "$out/engine/test_calls"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -D_GNU_SOURCE -I"$cetta" -I"$ref" -I"$out" \
    "$here/check_authored_command_cuts.c" "$out/relational.c" "$out/reference.c" "$ref/tcalc_calls.c" \
    "$out/engine"/tcalc_*.o -o "$out/check"
"$out/check" "$out/command-cut.tcalc"
(
    cd "$here/../../../lean/mettapedia"
    lake -Ktcalc --packages=tcalc-packages.json env sh -c '
        export LEAN_PATH="${1:+$1:}$LEAN_PATH"
        shift
        exec lean -DwarningAsError=true --run "$@"
    ' replay "${LEAN_PATH:-}" "$here/CheckAuthoredCommandKeys.lean" "$out/source.tcalc" "$out/command-cut.tcalc"
)
