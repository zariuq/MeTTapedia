#!/usr/bin/env bash
# Run every world of a directory on the kernel and compare its boards with
# the boards Lean computed.
#
# Classification: calibration fixture.
#
#   tools/run_worlds.sh CETTA WORLDS-DIRECTORY
#
# Prints one line a world: "same NAME" or "DIFFERENT NAME" with both boards;
# the exit status is the number of worlds that differ.
set -u
cetta=$1
worlds=$2
here=$(cd "$(dirname "$0")/.." && pwd)
different=0
for expected in "$worlds"/*.expected; do
  name=$(basename "$expected" .expected)
  got=$("$cetta" --lang petta "$here/operations.metta" "$here/kernel.metta" "$worlds/$name.metta" 2>&1 | grep '^(world ')
  if [ "$got" = "$(cat "$expected")" ]; then
    echo "same $name"
  else
    echo "DIFFERENT $name"
    echo "  lean:   $(cat "$expected")"
    echo "  kernel: $got"
    different=$((different + 1))
  fi
done
echo "worlds that differ: $different"
exit "$different"
