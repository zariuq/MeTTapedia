#!/usr/bin/env bash
# Split the Lean rendering of the LogicalFramework worlds into one program a world.
#
# Classification: derived (a transcription of lean/RenderWorlds.out, line for
# line; it adds only the send, run and report lines).
#
#   tools/make_worlds.sh RENDERING OUTPUT-DIRECTORY
#
# For each "world NAME" block it writes NAME.metta (every admission and claim
# sent as Lean rendered it, then the run and the two boards) and
# NAME.expected (the boards Lean computed).  The "presentation NAME" block
# becomes NAME.presentation.metta: the admissions alone.
set -eu
rendering=$1
out=$2
mkdir -p "$out"
awk -v out="$out" '
  function close_world() {
    if (name != "") {
      print "!(t0:run)" > file
      print "!(world " name " (accepted (t0:accepted)) (rules (t0:rules)))" > file
      close(file)
    }
  }
  /^world / { close_world(); name = $2; file = out "/" name ".metta"; expected = out "/" name ".expected"; next }
  /^presentation / { close_world(); name = ""; file = out "/" $2 ".presentation.metta"; mode = "presentation"; next }
  /^end$/ { if (mode == "presentation") close(file); mode = ""; next }
  /^A / { sub(/^A /, ""); print "!(t0:send-admission " $0 ")" > file; next }
  /^W / { sub(/^W /, ""); print "!(t0:send-claim " $0 ")" > file; next }
  /^accepted / { sub(/^accepted /, ""); acc = $0; next }
  /^rules / { sub(/^rules /, ""); print "(world " name " (accepted " acc ") (rules " $0 "))" > expected; close(expected); next }
' "$rendering"
