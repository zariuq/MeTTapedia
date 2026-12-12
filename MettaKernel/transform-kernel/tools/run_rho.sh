#!/usr/bin/env bash
# Check the rho calculus on the kernel: every rule of logic/rho_rules.metta is
# admitted, and every rho world ends with the boards Lean computed.
#
# Classification: calibration fixture.
#
#   tools/run_rho.sh CETTA WORK-DIRECTORY
#
# The worlds (worlds/rho, from lean/RenderRho.out by tools/make_worlds.sh)
# hold certificates of runs of CeTTa's rho programs to the residuals CETTA
# prints (tests/rho/programs.tsv), mutations of them, and hand-written forged
# claims.  Prints "rules admitted N of M", then tools/run_worlds.sh's line for
# each world; the exit status is the number of failures.
set -u
cetta=$1
work=$2
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$work"
printf '!(t0:run)\n!(size-atom (t0:rules))\n' > "$work/rules.metta"
expected=$(grep -c 'admit-rule' "$here/logic/rho_rules.metta")
got=$("$cetta" --lang petta "$here/operations.metta" "$here/kernel.metta" \
  "$here/logic/rho_rules.metta" "$work/rules.metta" 2>&1 | tail -1)
echo "rules admitted $got of $expected"
failures=0
[ "$got" = "$expected" ] || failures=1
"$here/tools/run_worlds.sh" "$cetta" "$here/worlds/rho"
failures=$((failures + $?))
exit "$failures"
