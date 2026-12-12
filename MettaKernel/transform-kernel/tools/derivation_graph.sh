#!/usr/bin/env bash
# Replay one article keeping its derivations, and report the derivation
# graph of one of its claims.
#
# Classification: calibration fixture.
#
#   tools/derivation_graph.sh CETTA WORK-DIRECTORY ARTICLE CLAIM
#
# CLAIM is the claim's name, ARTICLE-NAME:K for the K-th claim the reader
# sent (from 0).  With derivations kept, each accepted claim leaves
# (theorem CLAIM KEY JUDGMENT) for every theorem of its space and
# (derivation CLAIM KEY RULE KIDS) for every firing; the report is
# tests/derivation_graph.metta.
set -eu
cetta=$1
work=$2
article=$3
claim=$4
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$work"
name=$(basename "$article" .art)
printf '!(t0:run)\n!(t0:keep-derivations true)\n' > "$work/keep.metta"
"$here/tools/article_commands.sh" "$article" "$name" > "$work/$name.metta"
printf '!(graph:report %s)\n' "$claim" > "$work/graph.metta"
"$cetta" --lang petta --no-results "$here/operations.metta" "$here/kernel.metta" \
  "$here/logic/hol_rules.metta" "$work/keep.metta" \
  "$here/logic/opentheory_extensions.metta" "$here/opentheory_reader.metta" "$work/$name.metta" \
  "$here/tests/derivation_graph.metta" "$work/graph.metta" 2>&1
