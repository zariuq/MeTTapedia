#!/bin/sh
# Parked with rulec (2026-12-09): host_call_closure.tcalc no longer says export, so rulec emits none of the entry points this check calls.
# Run with RULEC, CETTA_SOURCE and an output directory.
set -eu
test "$#" -eq 3
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
rulec=$(realpath "$1")
cetta=$(realpath "$2")
mkdir -p "$3"
out=$(realpath "$3")

"$rulec" --tcalc-paper "$here/host_call_closure.tcalc" --emit "$out/closed_host.c" --emit-h "$out/closed_host.h"
cat > "$out/driver.mk" <<'MAKE'
.PHONY: check-indexed-host-closure
check-indexed-host-closure: $(BUILD_CONFIG_HEADER) $(FALLBACK_EVAL_TEST_LINK_OBJ) $(BRIDGE_DEPS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I"$(LIVE_OUT)" -o "$(LIVE_OUT)/check" \
	    "$(LIVE_TEST)" $(FALLBACK_EVAL_TEST_LINK_OBJ) $(LDFLAGS)
MAKE
make --no-print-directory -C "$cetta" -f Makefile -f "$out/driver.mk" \
    LIVE_OUT="$out" LIVE_TEST="$here/check_indexed_host_closure.c" check-indexed-host-closure
"$out/check" > "$out/observed.sexp"
(
    cd "$here/../../../lean/mettapedia"
    lake -Ktcalc --packages=tcalc-packages.json env sh -c '
        export LEAN_PATH="${1:+$1:}$LEAN_PATH"
        shift
        exec lean -DwarningAsError=true --run "$@"
    ' replay "${LEAN_PATH:-}" "$here/CheckHostCallClosure.lean" \
        "$here/host_call_closure.tcalc" "$out/observed.sexp" space
)
