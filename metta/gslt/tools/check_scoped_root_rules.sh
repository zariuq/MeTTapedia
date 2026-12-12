#!/bin/sh
# Parked with rulec (2026-12-09): ScopedRootRules.lean no longer writes export or (prefix "pc_"), so rulec emits neither the entry points nor the pc_ names these checks call.
# Run with RULEC, CETTA_SOURCE, TCALC_REFERENCE, an output directory and optionally CETTA.
set -eu
test "$#" -eq 4 || test "$#" -eq 5
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
rulec=$(realpath "$1")
cetta=$(realpath "$2")
reference=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")

(
    cd "$here/../../../lean/mettapedia"
    lake env lean -DwarningAsError=true --run "$here/ScopedRootRulesFixture.lean" "$out"
)
make -s -C "$reference" BUILD="$out/reference" "$out/reference/tcalc_engine.o" "$out/reference/test_calls"
for fixture in scoped-roots repeated-capture; do
    native="$out/$fixture.native"
    mkdir -p "$native"
    "$rulec" --tcalc-paper "$out/$fixture.tcalc" --emit "$native/scoped-roots.c" \
        --emit-h "$native/scoped-roots.h" --emit-reference "$native/scoped-roots-ref.c" \
        --emit-call-schedule "$native/schedule.jsonl"
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -D_GNU_SOURCE -DRC_CHECK_BINDERS \
        -I"$cetta" -I"$native" -I"$reference" "$native/scoped-roots.c" "$native/scoped-roots-ref.c" \
        "$here/check_scoped_root_rules.c" "$reference/tcalc_calls.c" "$out/reference"/tcalc_*.o \
        -o "$native/check"
    "$native/check" "$out/$fixture.tsv"
done

if [ "$#" -eq 5 ]; then
    runner=$(realpath "$5")
    authored="$here/../examples/evaluation/MegalodonConversion.module"
    cat > "$out/reference-publication.mk" <<'MAKE'
check-lazily-reference:
	$(CC) $(MEGALODON_TEST_CFLAGS) -I. -Inative/megalodon -I"$(REFERENCE)" \
	    "$(REFERENCE_OUT)/Lazily-reference.c" "$(REFERENCE_TEST)" "$(REFERENCE)/tcalc_calls.c" \
	    "$(REFERENCE_ENGINE)"/tcalc_*.o native/megalodon/mg_reference_conversion.c \
	    $(MEGALODON_KERNEL_SRC) -o "$(REFERENCE_OUT)/check-Lazily-reference"
MAKE
    check_reference() {
        source=$1
        work=$2
        mkdir -p "$work"
        python3 "$cetta/tools/rulec/build_private_call_observer.py" "$rulec" "$source" "$work/WeakHead.so" \
            --theory Computation --strategy WeakHead --comparison Conversion --lean-root "$here/../../../lean/mettapedia" \
            --emit-reference "$work/Lazily-reference.c"
        make --no-print-directory -C "$cetta" -f Makefile -f "$out/reference-publication.mk" \
            REFERENCE="$reference" REFERENCE_ENGINE="$out/reference" REFERENCE_OUT="$work" \
            REFERENCE_TEST="$here/check_lazy_reference.c" check-lazily-reference
        "$work/check-Lazily-reference" "$work/reference-positioned.jsonl"
        (
            cd "$here/../../../lean/mettapedia"
            lake env lean -DwarningAsError=true --run "$here/replay_megalodon_positioned.lean" \
                "$work/reference-positioned.jsonl" "$work/reference-positioned-receipts.json"
        )
    }
    check_reference "$authored" "$out"
    python3 "$here/check_scoped_strategy.py" "$cetta" "$runner" "$out/WeakHead.so" "$out" --comparison
    (
        cd "$here/../../../lean/mettapedia"
        lake env lean -DwarningAsError=true --run "$here/ScopedRootRulesFixture.lean" "$out" readback
        lake env lean -DwarningAsError=true "$out/CheckCompiledComparison.lean"
    )
    python3 "$here/make_reference_layout_fixtures.py" "$authored" "$out/reordered.module" "$out/moved-ports.module"
    for layout in reordered moved-ports; do
        check_reference "$out/$layout.module" "$out/$layout"
        cmp "$out/reference-positioned-receipts.json" "$out/$layout/reference-positioned-receipts.json"
    done
fi

for fixture in weakened-capture two-binder-capture literal-binder; do
    if "$rulec" --tcalc-paper "$out/$fixture.tcalc" --emit "$out/$fixture.c" \
        > "$out/$fixture.log" 2>&1; then
        echo "$fixture compiled through the unary binder backend" >&2
        exit 1
    fi
    rg -Fq 'unsupported (lam ...) body shape' "$out/$fixture.log"
done
