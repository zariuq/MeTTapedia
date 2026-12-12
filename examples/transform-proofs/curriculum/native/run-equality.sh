#!/bin/sh
# Usage: sh run-equality.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
sh "$here/build-proof.sh" "$1" "$2" equality
out=$(CDPATH= cd -- "$2" && pwd)
"$out/equality" "$here/../01-equality.tcalc"
