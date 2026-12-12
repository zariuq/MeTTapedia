#!/bin/sh
# Arguments are the test_megalodon_paper_admission binary and output directory.
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
binary=$(realpath "$1")
mkdir -p "$2"
out=$(realpath "$2")
"$binary" --print-definition-reads > "$out/megalodon-definition-reads.tcalc"
(
    cd "$here/../../../lean/mettapedia"
    lake -R -Ktcalc --packages=tcalc-packages.json env sh -c '
        export LEAN_PATH="${1:+$1:}$LEAN_PATH"
        shift
        exec lean -DwarningAsError=true --run "$@"
    ' replay "${LEAN_PATH:-}" "$here/CheckMegalodonPaperReads.lean" "$out/megalodon-definition-reads.tcalc"
)
