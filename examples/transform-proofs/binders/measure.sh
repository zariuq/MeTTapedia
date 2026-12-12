#!/usr/bin/env bash
# Measures the four treatments side by side: firings, time, and what is trusted.
#
#   ./measure.sh          after ./run.sh has built build/
#
# Time: the least of 30 runs. For the three reference-kernel treatments it is the time between the first and the
# last firing of every measured proof; for bound names it is mm0_tcalc's own total for each proof file less its
# total for the theory alone (so reading the proof is in it).
# Trusted lines: lines that could make a false theorem if they were wrong. Rule data and checking code are
# counted as source lines that are neither blank nor comment. Kernel code is counted as the lines gcov reports
# executed while the proofs and controls run; for the checked treatment the lines run while the matcher proposes
# (on a copy of the state) are left out.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
WS="${WORKSPACE:-$(cd "$HERE/../../../.." && pwd)}"
TCALC="$WS/tcalc"
REF="$TCALC/reference"
B="$HERE/build"
[ -x "$B/checked" ] || { echo "run ./run.sh first"; exit 2; }
code() { grep -v -E '^\s*$|^\s*(/\*|\*|//|--|;)' "$@" | wc -l; }
least() { sort -n | head -1; }

echo "== firings and time (least of 30 runs)"
for t in scoped checked clauses; do
  for i in $(seq 30); do "$B/$t" | sed -n 's/.*all measured proofs: \([0-9]*\) us.*/\1/p'; done | least >"$B/$t.us"
  firings=$("$B/$t" | awk '/firings/ && !/control/ {for (i = 1; i <= NF; i++) if ($i == "firings") s += $(i + 1)} END {print s}')
  printf '  %-8s %4s firings  %6s us' "$t" "$firings" "$(cat "$B/$t.us")"
  [ "$t" = checked ] && printf '   (%s)' "$("$B/checked" | sed -n 's/.*; of it \(.*\)/\1/p')"
  echo
done
proofs="p1 p2 p3 p4 p5 p6 p7 p10 lean16 lessons-eta-beta"
ms() { "$B/mm0_tcalc" "$1" --proof-only | sed -n 's/.*\[total \([0-9.]*\) ms\].*/\1/p'; }
steps=0; total=0
for i in $(seq 30); do ms "$HERE/names/theory.mmu"; done | least >"$B/theory.ms"
for p in $proofs; do
  cat "$HERE/names/theory.mmu" "$HERE/names/$p.mmu" >"$B/$p.mmu"
  steps=$((steps + $("$B/mm0_tcalc" "$B/$p.mmu" --proof-only | sed -n 's/.*(\([0-9]*\) steps).*/\1/p')))
  for i in $(seq 30); do ms "$B/$p.mmu"; done | least >"$B/$p.ms"
  total=$(awk -v a="$total" -v b="$(cat "$B/$p.ms")" -v c="$(cat "$B/theory.ms")" 'BEGIN {d = b - c; if (d < 0) d = 0; print a + d * 1000}')
done
printf '  %-8s %4s steps    %6.0f us   (the same proofs; reading each proof file is in the time)\n' names "$steps" "$total"

echo
echo "== trusted lines"
COV="$B/cov"
mkdir -p "$COV"
executed() { # executed <dir> <source file>: lines of the source that ran
  (cd "$1" && gcov -o . "$2" 2>/dev/null | awk -v f="$(basename "$2")" '$0 ~ "File .*" f "\047" {hit = 1} hit && /Lines executed/ {split($2, a, ":"); sub("%", "", a[2]); printf "%.0f of %d\n", a[2] * $4 / 100, $4; exit}')
}
kernel() { # kernel <name> <defines> <source> [extra objects]: build with coverage and run
  local d="$COV/$1"; mkdir -p "$d"; find "$d" -maxdepth 1 -type f -delete
  cc -std=c11 -O0 --coverage -D_GNU_SOURCE -c "$REF/tcalc_ref.c" -o "$d/tcalc_ref.o" || return 1
  cc -std=c11 -O0 --coverage -D_GNU_SOURCE -Wno-unused-function $2 -I"$REF" -I"$REF/binders" -I"$HERE" "$HERE/$3" \
     "$d/tcalc_ref.o" "$B"/tcalc_x86_*.o "$B/rk.o" ${4:-} -o "$d/run" || return 1
  (cd "$d" && ./run >/dev/null)
  executed "$d" "$REF/tcalc_ref.c"
}
k_scoped=$(kernel scoped "" scoped.c)
k_checked=$(kernel checked "-DCHECKED -DCOVERAGE" scoped.c)
k_clauses=$(kernel clauses "" clauses.c "$B/bl.o")
d="$COV/names"; mkdir -p "$d"; find "$d" -maxdepth 1 -type f -delete
cc -std=gnu11 -O0 --coverage -I"$TCALC" -c "$TCALC/tcalc.c" -o "$d/tcalc.o" 2>/dev/null &&
  cc -std=gnu11 -O0 --coverage -I"$TCALC" "$TCALC/mm0_tcalc.c" "$d/tcalc.o" "$TCALC/compiled/ordinary_flat_cesta_runtime.o" -o "$d/run" 2>/dev/null
for p in $proofs p2-renamed p9 p10-renamed; do
  cat "$HERE/names/theory.mmu" "$HERE/names/$p.mmu" >"$d/$p.mmu"; (cd "$d" && ./run "$p.mmu" --proof-only >/dev/null 2>&1)
done
k_names=$(executed "$d" "$TCALC/tcalc.c")
raised=$(awk '/^static rules_t rules_at/,/^}/' "$HERE/scoped.c" | code)
printf '  %-8s rule data %4s lines (clauses.c rules, and the clause rules of bl.c: %s);  kernel run: %s lines of tcalc_ref.c\n' \
  clauses "$(awk '/^static rules_t rules\(void\)/,/^}/' "$HERE/clauses.c" | code)" "$(awk '/^bl \*bl_new/,/^}/' "$REF/binders/bl.c" | code)" "$k_clauses"
printf '  %-8s rule data %4s lines (theory.mmu);  kernel run: %s lines of tcalc.c;  reader mm0_tcalc.c %s lines\n' \
  names "$(code "$HERE/names/theory.mmu")" "$k_names" "$(code "$TCALC/mm0_tcalc.c")"
printf '  %-8s rule data %4s lines for each prefix depth (rules_at, raised by hand; three depths used);  kernel run: %s lines of tcalc_ref.c\n' \
  scoped "$raised" "$k_scoped"
printf '  %-8s rule data %4s lines (laws.h, written once);  check %s lines (instance.h);  kernel run: %s lines of tcalc_ref.c\n' \
  checked "$(code "$HERE/laws.h")" "$(code "$HERE/instance.h")" "$k_checked"
echo "  whole files, for scale: tcalc_ref.c $(code "$REF/tcalc_ref.c") lines; tcalc.c $(code "$TCALC/tcalc.c") lines"
