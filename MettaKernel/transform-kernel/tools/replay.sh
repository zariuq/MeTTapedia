#!/usr/bin/env bash
# Replay OpenTheory articles on the kernel, in one session, in the order given.
#
# Classification: calibration fixture.
#
#   tools/replay.sh CETTA WORK-DIRECTORY [--lemmas] ARTICLE...
#
# Each article is first written as reader calls (tools/article_commands.sh)
# into WORK-DIRECTORY; the session then loads the shared operations, the
# kernel, the rules of the logic, the owner's extensions and the reader, and
# reads the articles one after another.  An article's exported theorems stay
# on the boards for the articles after it.  Prints the reader's lines: one
# (article NAME (exports E) (passed P) (errors N) ...) an article, and an
# (ot:error ...) or (ot:thm-check-failed ...) line for each failure.
set -eu
cetta=$1
work=$2
shift 2
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$work"
printf '!(t0:run)\n' > "$work/run.metta"
programs=()
if [ "${1:-}" = "--lemmas" ]; then
  shift
  printf '!(change-state! &ot:lemmas true)\n' > "$work/lemmas.metta"
  programs+=("$work/lemmas.metta")
fi
for article in "$@"; do
  name=$(basename "$article" .art)
  "$here/tools/article_commands.sh" "$article" "$name" > "$work/$name.metta"
  programs+=("$work/$name.metta")
done
"$cetta" --lang petta --no-results \
  "$here/operations.metta" "$here/kernel.metta" \
   "$here/logic/hol_rules.metta" "$work/run.metta" \
  "$here/logic/opentheory_extensions.metta" "$here/opentheory_reader.metta" \
  "${programs[@]}" 2>&1
