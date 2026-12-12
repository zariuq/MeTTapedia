#!/usr/bin/env bash
# Replay a list of articles, each in a session of its own, and record one
# line an article.
#
# Classification: calibration fixture.
#
#   tools/replay_corpus.sh CETTA WORK-DIRECTORY RESULTS LIST [JOBS [PREFIX...]]
#
# LIST names one article file a line.  Each article is replayed alone with
# lemmas on (tools/replay.sh --lemmas), so every axiom command of it is a
# hypothesis of its claims.  JOBS articles run at a time (default 1).  The
# words of PREFIX, if any, are put before each article's command: the place
# for the caller's bound on one article.  RESULTS gets, an article:
#
#   NAME STATUS SECONDS EXPORTS PASSED ERRORS CLAIMS NODES
#
# STATUS is replayed (every thm check passed, no error), failed, or
# no-report:CODE when the session ended without its report (CODE is its exit
# status).  The reader's own lines are kept in WORK-DIRECTORY/NAME.log.
set -u
export LC_ALL=C
cetta=$1
work=$2
results=$3
list=$4
jobs=${5:-1}
shift $(( $# < 5 ? $# : 5 ))
prefix="$*"
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$work"
one() {
  article=$1
  name=$(basename "$article" .art)
  dir=$(basename "$(dirname "$article")")
  [ "$name" = "$dir" ] || name="$dir.$name"
  start=$(date +%s.%N)
  $prefix "$here/tools/replay.sh" "$cetta" "$work/$name.d" --lemmas "$article" > "$work/$name.log" 2>&1
  code=$?
  seconds=$(echo "$(date +%s.%N) - $start" | bc)
  rm -f "$work/$name.d"/*.metta; rmdir "$work/$name.d" 2>/dev/null
  line=$(grep '^(article ' "$work/$name.log" | tail -1)
  if [ -n "$line" ]; then
    set -- $(echo "$line" | sed 's/[()"]/ /g')
    exports=$4; passed=$6; errors=$8; claims=${10}; nodes=${12}
    if [ "$exports" = "$passed" ] && [ "$errors" = 0 ]; then status=replayed; else status=failed; fi
  else
    exports=-; passed=-; errors=-; claims=-; nodes=-
    status="no-report:$code"
  fi
  printf '%s %s %.1f %s %s %s %s %s\n' "$name" "$status" "$seconds" "$exports" "$passed" "$errors" "$claims" "$nodes" >> "$results"
}
export -f one
export cetta work results here prefix
xargs -a "$list" -P "$jobs" -I{} bash -c 'one "$@"' _ {}
