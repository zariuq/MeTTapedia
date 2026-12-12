#!/usr/bin/env bash
# Read every article of a directory alone and compare the reader's verdict with the verdict of
# the real OpenTheory tool recorded in the directory's stock_verdicts.txt.
#
# Classification: calibration fixture.
#
#   tools/compare_with_stock.sh CETTA WORK-DIRECTORY [ARTICLE-DIRECTORY]
#       (default: tests/articles/audit)
#
# Prints one line an article: "agree", "differs as recorded" or "DIFFERS"; the exit status is the
# number of articles whose verdict differs without being recorded as differing.
set -u
cetta=$1
work=$2
here=$(cd "$(dirname "$0")/.." && pwd)
dir=${3:-$here/tests/articles/audit}
mkdir -p "$work"
different=0
while read -r name stock reason; do
  case "$name" in ''|'#'*) continue;; esac
  out=$("$here/tools/replay.sh" "$cetta" "$work/$name" "$dir/$name.art" 2>&1)
  line=$(printf '%s\n' "$out" | grep -E '^\(article ' | tail -1)
  exports=$(printf '%s\n' "$line" | sed -n 's/.*(exports \([0-9]*\)).*/\1/p')
  passed=$(printf '%s\n' "$line" | sed -n 's/.*(passed \([0-9]*\)).*/\1/p')
  errors=$(printf '%s\n' "$line" | sed -n 's/.*(errors \([0-9]*\)).*/\1/p')
  failure=$(printf '%s\n' "$out" | grep -E '^\((ot:error|ot:thm-check-failed)|^error' | head -1)
  if [ -n "$line" ] && [ "${errors:-1}" = 0 ] && [ "${exports:-x}" = "${passed:-y}" ] && [ -z "$failure" ]; then
    reader=ACCEPT
  else
    reader=REFUSE
  fi
  if [ "$reader" = "$stock" ]; then
    echo "agree $name ($stock)"
  elif [ -n "$reason" ]; then
    echo "differs as recorded $name: stock $stock, reader $reader ($reason)"
  else
    echo "DIFFERS $name: stock $stock, reader $reader"
    different=$((different + 1))
  fi
done < "$dir/stock_verdicts.txt"
echo "verdicts that differ: $different"
exit "$different"
