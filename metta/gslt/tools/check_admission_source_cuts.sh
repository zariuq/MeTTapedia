#!/bin/sh
# Parked with rulec (2026-12-09): admission_source_cuts.tcalc no longer says export or (memo ...), so rulec emits neither the entry points nor the memo tables this check reads.
# Arguments are the RuleC binary, CeTTa source tree and output directory.
# The Lean modules are built by the TCalcIntegration profile.
set -eu
test "$#" -eq 3
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
rulec=$(realpath "$1")
cetta=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
source="$here/admission_source_cuts.tcalc"

"$rulec" --tcalc-paper "$source" --checked-admissions --emit "$out/admission.c" --emit-h "$out/admission.h"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -I"$cetta" -I"$out" \
    "$here/check_admission_source_cuts.c" "$out/admission.c" -o "$out/check"
"$out/check" > "$out/publication-cuts.tcalc"
(
    cd "$here/../../../lean/mettapedia"
    lake -Ktcalc --packages=tcalc-packages.json env sh -c '
        export LEAN_PATH="${1:+$1:}$LEAN_PATH"
        shift
        exec lean -DwarningAsError=true --run "$@"
    ' replay "${LEAN_PATH:-}" "$here/CheckAdmissionSourceCuts.lean" "$source" "$out/publication-cuts.tcalc"
)
