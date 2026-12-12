#!/bin/sh
set -eu
test "$#" -eq 4
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
rulec=$(realpath "$1")
cetta=$(realpath "$2")
runner=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
authored="$here/../examples/evaluation/MegalodonConversion.module"
publication="$here/../../../examples/transform-proofs/scoped-conversion/check_megalodon_publication.py"

compile_comparison() {
    mkdir -p "$2"
    python3 "$cetta/tools/rulec/build_private_call_observer.py" "$rulec" "$1" "$2/Comparison.so" \
        --theory Computation --strategy WeakHead --comparison Conversion \
        --lean-root "$here/../../../lean/mettapedia" --emit-native-source "$2/native"
    rg -q '^#define PC_NAMED_SPINE 1$' "$2/native/wire.h"
    nm -D --defined-only "$2/Comparison.so" | rg -q ' cetta_ranked_named_v1$'
    nm -D --defined-only "$2/Comparison.so" | rg -q ' cetta_ranked_stream_v1$'
    make --no-print-directory -C "$cetta" -f Makefile -f "$out/driver.mk" \
        LIVE_OUT="$2" LIVE_TEST="$here/check_live_megalodon.c" check-live-megalodon
}

replay_comparison() {
    "$1/check" --positioned "$1/positioned.jsonl" "$cetta/examples/tcalc_hotg_checked_source.mg"
    (
        cd "$here/../../../lean/mettapedia"
        lake env lean -DwarningAsError=true --run "$here/replay_megalodon_positioned.lean" \
            "$1/positioned.jsonl" "$1/positioned-receipts.json"
    )
}

cat > "$out/driver.mk" <<'MAKE'
check-live-megalodon:
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -DRC_CHECK_BINDERS -I. -I"$(LIVE_OUT)/native" \
	    -c "$(LIVE_TEST)" -o "$(LIVE_OUT)/check.o"
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -DRC_CHECK_BINDERS -I. -I"$(LIVE_OUT)/native" \
	    -c "$(LIVE_OUT)/native/compiled.c" -o "$(LIVE_OUT)/calls.o"
	$(CC) $(MEGALODON_TEST_CFLAGS) -I. -Inative/megalodon $(MEGALODON_KERNEL_SRC) \
	    "$(LIVE_OUT)/check.o" "$(LIVE_OUT)/calls.o" -o "$(LIVE_OUT)/check"
MAKE
compile_comparison "$authored" "$out"
"$out/check" "$out/live-packet.json"
(
    cd "$here/../../../lean/mettapedia"
    lake env lean -DwarningAsError=true Mettapedia/Languages/Megalodon/ComparisonLivePublication.lean
)
replay_comparison "$out"
python3 "$publication" "$runner" "$cetta" "$out/positioned-publication" --positioned "$out/positioned-receipts.json"
python3 "$publication" "$runner" "$cetta" "$out/publication" --live "$out/live-packet.json"
python3 "$publication" "$runner" "$cetta" "$out/dispatch" --dispatch "$out/Comparison.so"
python3 "$publication" "$runner" "$cetta" "$out/document-audit" --document-audit "$out/Comparison.so"

python3 "$here/make_reference_layout_fixtures.py" "$authored" "$out/reordered.module" "$out/moved-ports.module"
for layout in reordered moved-ports; do
    case_dir="$out/$layout"
    compile_comparison "$out/$layout.module" "$case_dir"
    replay_comparison "$case_dir"
    cmp "$out/positioned-receipts.json" "$case_dir/positioned-receipts.json"
    python3 "$publication" "$runner" "$cetta" "$case_dir/document-audit" --document-audit "$case_dir/Comparison.so"
done
