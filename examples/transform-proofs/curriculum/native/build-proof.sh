#!/bin/sh
set -eu
test "$#" -eq 3
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
workspace=$(CDPATH= cd -- "$here/../../../../.." && pwd)
ref=$workspace/tcalc/reference
mkdir -p "$2"
out=$(CDPATH= cd -- "$2" && pwd)
theory=$3
repo=$workspace/hyperon/cetta-megalodon-source-20261104
source=$here/$theory.tcalc
case "$theory" in
    induction|decision)
        cat "$source" "$here/propositional-evaluation.tcalc" > "$out/$theory.tcalc"
        source=$out/$theory.tcalc
        ;;
esac
"$1" --tcalc-paper "$source" --emit-reference "$out/$theory-plan.c" \
    --emit "$out/$theory-native.c" --emit-h "$out/$theory-native.h"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -I"$repo" \
    -c "$out/$theory-native.c" -o "$out/$theory-native.o"
make -s -C "$ref" BUILD="$out/reference" "$out/reference/tcalc_engine.o" "$out/reference/test_calls"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -D_GNU_SOURCE -I"$ref" -I"$out" -I"$repo" \
    "$here/check_$theory.c" "$out/$theory-plan.c" "$out/$theory-native.o" "$ref/tcalc_calls.c" \
    "$out/reference"/tcalc_*.o -o "$out/$theory"
