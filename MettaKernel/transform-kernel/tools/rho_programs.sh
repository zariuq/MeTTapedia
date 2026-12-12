#!/usr/bin/env bash
# Write the manifest of the rho programs whose runs the rho worlds certify.
#
# Classification: calibration fixture (the residuals are the reference
# interpreter's; the programs are CeTTa's rho fixtures).
#
#   tools/rho_programs.sh CETTA RHO-TESTS-DIRECTORY > tests/rho/programs.tsv
#
# RHO-TESTS-DIRECTORY holds the subdirectories rhocalc_run and rhocalc of
# CeTTa's tests.  One line a program, five fields separated by tabs:
#
#   NAME  MODE  STEPS  PROGRAM  RESIDUAL
#
# PROGRAM is the program in mrho syntax on one line (a .rho program is first
# translated by CETTA); RESIDUAL is what `CETTA --lang rhocalc` prints for it.
# MODE run: the run stops by itself.  MODE limit: it does not stop within 64
# COMM reductions, so RESIDUAL is the state after STEPS reductions.  A program
# CETTA refuses is skipped with a line "# skip NAME".
set -u
cetta=$1
dir=$2
one_line() { tr '\n' ' ' | sed 's/[[:space:]]\+/ /g; s/^ //; s/ $//'; }
emit() { # name file syntax
  name=$1; file=$2; syntax=$3
  if [ "$syntax" = rho ]; then
    program=$("$cetta" --translate --lang rhocalc --syntax rho --lang rhocalc --syntax mrho "$file" 2>/dev/null | one_line)
  else
    program=$(grep -v '^[[:space:]]*;' "$file" | one_line)
  fi
  [ -n "$program" ] || { echo "# skip $name"; return; }
  printf '%s\n' "$program" > "$tmp"
  residual=$("$cetta" --rho-reduction-limit 64 --lang rhocalc --syntax mrho "$tmp" 2>/dev/null | one_line)
  status=$?
  if "$cetta" --rho-reduction-limit 64 --lang rhocalc --syntax mrho "$tmp" 2>&1 >/dev/null | grep -q 'limit exhausted'; then
    residual=$("$cetta" --rho-reduction-limit 2 --lang rhocalc --syntax mrho "$tmp" 2>/dev/null | one_line)
    printf '%s\tlimit\t2\t%s\t%s\n' "$name" "$program" "$residual"
  elif [ -z "$residual" ] || printf '%s' "$residual" | grep -q '^error'; then
    echo "# skip $name"
  else
    printf '%s\trun\t0\t%s\t%s\n' "$name" "$program" "$residual"
  fi
  : "$status"
}
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
for f in "$dir"/rhocalc_run/*.mrho "$dir"/rhocalc/*.mrho; do
  [ -f "$f" ] || continue
  sub=$(basename "$(dirname "$f")")
  emit "$sub.$(basename "$f" .mrho)" "$f" mrho
done
for f in "$dir"/rhocalc_run/*.rho "$dir"/rhocalc/*.rho; do
  [ -f "$f" ] || continue
  base="${f%.rho}"
  [ -f "$base.mrho" ] && continue
  sub=$(basename "$(dirname "$f")")
  emit "$sub.$(basename "$f" .rho)" "$f" rho
done
