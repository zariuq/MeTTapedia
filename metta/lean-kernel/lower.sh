#!/usr/bin/env bash
# Lower a GSLT module's theory to a PeTTa program, by CeTTa's direct compositional lowering.
#
#   lower.sh MODULE THEORY RELATION OUT.metta [ENTRY-MODE [HOST.metta ...]]
#
# MODULE    a .module file; THEORY one of its theories; RELATION the rewrite relation to lower
# OUT       the PeTTa program to write (its rule export is written beside it as OUT.rules)
# ENTRY-MODE the relation's mode, default RELATION:10 (first argument in, second out)
# HOST      presentations of the host relations the module's premises ask, compiled with it
#
# Environment: CETTA_BIN is a CeTTa binary built with the gslt and json modules;
# LANGDEF_COMPILE is the matching langdef-compile binary; CETTA_LIB is CeTTa's lib directory.
set -euo pipefail

if [ $# -lt 4 ]; then
  sed -n '2,13p' "$0" >&2
  exit 2
fi
module=$1 theory=$2 relation=$3 out=$4 mode=${5:-$3:10}
shift $(( $# < 5 ? $# : 5 ))
hosts=()
for h in "$@"; do hosts+=(--source "$h"); done
: "${CETTA_BIN:?set CETTA_BIN to a CeTTa binary built with the gslt module}"
: "${LANGDEF_COMPILE:?set LANGDEF_COMPILE to the matching langdef-compile binary}"
: "${CETTA_LIB:?set CETTA_LIB to the CeTTa lib directory}"

rules=$out.rules
"$CETTA_BIN" --lang petta --profile extended --no-results \
  "$CETTA_LIB/module_rules_export.metta" "$module" "$theory" "$relation" "$rules"
[ -s "$rules" ] || { echo "lower.sh: no rules exported for $theory/$relation" >&2; exit 1; }
"$LANGDEF_COMPILE" petta-direct --source "$rules" "${hosts[@]}" --entry-mode "$mode" --out "$out"
[ -s "$out" ] || { echo "lower.sh: no program written" >&2; exit 1; }
echo "$out"
