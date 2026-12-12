#!/bin/sh
# Parked with rulec (2026-12-09): host_call_closure.tcalc and fresh_call_closure.tcalc no longer say export, so rulec emits none of the entry points these checks call.
# Run with RULEC, CETTA_SOURCE and an output directory.
# The Lean modules are built by the TCalcIntegration profile.
set -eu
test "$#" -eq 3
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
rulec=$(realpath "$1")
cetta=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")
fixture="$cetta/tests/rulec/returns"
observe() (
    artifact=$1
    "$rulec" --tcalc-paper "$artifact/retained.tcalc" --trace-call-ports \
        --emit "$artifact/retained.c" --emit-h "$artifact/retained.h"
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -I"$cetta" -I"$artifact" \
        "$here/check_retained_return_replay.c" -o "$artifact/check-retained-replay"
    "$artifact/check-retained-replay" > "$artifact/returns.sexp"
)
cat "$fixture/relational.tcalc" "$fixture/retained_contexts.tcalc" > "$out/retained.tcalc"
observe "$out"
mkdir -p "$out/changed"
sed 's/(each \$x \$xs (require-blue \$x) :carrier palette-cons)/(each $x $xs (require-blue B) :carrier palette-cons)/' \
    "$out/retained.tcalc" > "$out/changed/retained.tcalc"
observe "$out/changed"
mkdir -p "$out/scheduled"
python3 - "$out/retained.tcalc" "$out/scheduled/retained.tcalc" <<'PY'
from pathlib import Path
import sys

source, target = map(Path, sys.argv[1:])
text = source.read_text()
outside = """(infer outside-colour
  (empty (Local))
  (observed-colour $key $value)
  --- (outside-colour $key $value))"""
scheduled = """(infer outside-refused
  (check (/= $key Key1))
  --- (outside-colour $key Blue))
(infer outside-colour
  (observed-colour $key $value)
  (check (= $key Key1) (/= $key Blue) (/= $value Key1))
  (empty (Local))
  --- (outside-colour $key $value))"""
assert text.count(outside) == 1
target.write_text(text.replace(outside, scheduled))
PY
observe "$out/scheduled"

"$rulec" --tcalc-paper "$here/host_call_closure.tcalc" --emit "$out/closed_host.c" --emit-h "$out/closed_host.h"
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -I"$cetta" -I"$out" \
    "$here/check_host_call_closure.c" -o "$out/check-host-closure"
"$out/check-host-closure" > "$out/host-closure.sexp"

"$rulec" --tcalc-paper "$here/fresh_call_closure.tcalc" --emit "$out/fresh_close.c" --emit-h "$out/fresh_close.h" \
    --emit-call-schedule "$out/fresh-schedule.jsonl" --trace-call-ports
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -I"$cetta" -I"$out" \
    "$here/check_fresh_call_closure.c" -o "$out/check-fresh-closure"
"$out/check-fresh-closure" > "$out/fresh-closure.sexp"
python3 - "$out/fresh-schedule.jsonl" "$here/fresh_call_closure.tcalc" "$out/unbound-scope.tcalc" <<'PY'
import json
from pathlib import Path
import sys

schedule, source, rejected = map(Path, sys.argv[1:])
clauses = {}
for line in schedule.read_text().splitlines():
    event = json.loads(line)
    if event[0] == "clause":
        clause = clauses.setdefault(event[1], [])
    else:
        clause.append(event)

for name in ("distinct-guard", "aliased-guard"):
    guard, lookup, _ = clauses[name]
    assert guard[0] == "scoped-check" and lookup[0] == "search"
    assert guard[-1] == lookup[-1] and [scope[0] for scope in guard[-1]] == ["with"]
for name, scopes in (("scope-not-empty", ["with"]), ("scope-reset-empty", ["with", "reset"])):
    empty, _ = clauses[name]
    assert empty[0] == "empty" and [scope[0] for scope in empty[-1]] == scopes

text = source.read_text()
original = "(with (Owner Key Yes) (empty (Owner)))"
assert text.count(original) == 1
rejected.write_text(text.replace(original, "(with (Owner $unbound Yes) (check (/= Key Yes)))"))
PY
if "$rulec" --tcalc-paper "$out/unbound-scope.tcalc" --emit "$out/unbound-scope.c" > "$out/unbound-scope.log" 2>&1; then
    echo 'a scoped test admitted an unbound assumption' >&2
    exit 1
fi
rg -F 'unbound input for premise check' "$out/unbound-scope.log" > /dev/null

(
    cd "$here/../../../lean/mettapedia"
    check() {
        lake -Ktcalc --packages=tcalc-packages.json env sh -c '
            export LEAN_PATH="${1:+$1:}$LEAN_PATH"
            shift
            exec lean -DwarningAsError=true --run "$@"
        ' replay "${LEAN_PATH:-}" "$@"
    }
    check "$here/CheckRetainedReturnReplay.lean" \
        "$out/retained.tcalc" "$out/returns.sexp" "$out/changed/retained.tcalc" "$out/changed/returns.sexp" \
        "$out/scheduled/retained.tcalc" "$out/scheduled/returns.sexp"
    check "$here/CheckHostCallClosure.lean" "$here/host_call_closure.tcalc" "$out/host-closure.sexp"
    check "$here/CheckFreshCallClosure.lean" "$here/fresh_call_closure.tcalc" "$out/fresh-closure.sexp"
)
