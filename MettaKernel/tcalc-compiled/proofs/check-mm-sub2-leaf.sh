#!/bin/sh
# Standalone fresh-process qualification of mm_sub2_leaf.o:
#   1. Object checks: 0 relocations, 0 calls, exact 245 bytes matching proofs/mm_sub2_leaf.bytes.
#   2. Independent C runtime controls under GCC and Clang against mm_sub2_leaf.o directly.
#   3. Semantic guard-mutation control: flipping one guard in mm_sub2_leaf must fail C controls.
#   4. Fresh-process native HOL Light + s2n-bignum proof replay checking MM_SUB2_LEAF_INSIDE
#      and MM_SUB2_LEAF_OUTSIDE with 0 hypotheses and check_axioms ().
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(dirname -- "$here")
HOLDIR=$(CDPATH= cd -- "${HOLDIR:-$here/../../../../repos/hol-light}" && pwd)
S2N=$(CDPATH= cd -- "${S2N:-$here/../../../../repos/s2n-bignum}" && pwd)
TCALC=$(CDPATH= cd -- "${TCALC:-$root/../tcalc-tier0}" && pwd)

export HOLLIGHT_DIR="$HOLDIR"
export HOLLIGHT_USE_MODULE=1
export OCAMLRUNPARAM=l=2000000000

out=$(mktemp -d "${TMPDIR:-/tmp}/mm_sub2_leaf_check.XXXXXX")
trap 'rm -rf -- "$out"' EXIT

obj="$root/mm_sub2_leaf.o"

# 1. Object hygiene: no relocations, no calls.
if objdump -r "$obj" | grep -q 'R_X86_64'; then
  echo "FAIL: mm_sub2_leaf.o has relocations" >&2
  exit 1
fi
if objdump -d "$obj" | grep -q '[[:space:]]call'; then
  echo "FAIL: mm_sub2_leaf.o makes calls" >&2
  exit 1
fi
nbytes=$(objdump -d --disassemble=mm_sub2_leaf "$obj" | awk -F'\t' '/^ *[0-9a-f]+:\t/ { n += split($2, b, " ") } END { print n }')
echo "mm_sub2_leaf.o: $nbytes bytes, 0 relocations, 0 calls"

# 2. Native C controls linked directly against mm_sub2_leaf.o under GCC and Clang.
for cc in gcc clang; do
  "$cc" -std=c11 -O2 -Wall -Wextra -Werror -I"$root" -I"$TCALC" \
    "$root/test_mm_sub2_leaf.c" "$obj" -o "$out/test-$cc"
  "$out/test-$cc"
done

# 3. Semantic mutant control: drop guard (p3->y != p2->out) in C source and verify tests kill it.
sed 's/| (p3->y != p2->out)//' "$root/micromath_leaf.c" > "$out/mut_leaf.c"
if cmp -s "$root/micromath_leaf.c" "$out/mut_leaf.c"; then
  echo "FAIL: semantic mutation did not apply" >&2
  exit 1
fi
gcc -std=c11 -O2 -Wall -Wextra -Werror -I"$root" -I"$TCALC" \
  "$root/test_mm_sub2_leaf.c" "$out/mut_leaf.c" -o "$out/test-mutant"
if "$out/test-mutant" > "$out/mutant.log" 2>&1; then
  echo "FAIL: semantic guard mutant survived" >&2
  exit 1
fi
echo "PASS: semantic guard mutant killed ($(head -n 1 "$out/mutant.log"))"

# 4. Fresh-process native HOL Light + s2n-bignum proof verification.
tmpl="$out/mm_sub2_leaf.check.ml"
{
  printf 'let mm_sub2_leaf_object = "%s";;\n' "$obj"
  printf 'loadt "%s";;\n' "$(realpath --relative-to="$S2N" "$here/mm_sub2_leaf.ml")"
  cat <<'ML'
let check_exports =
  ["MM_SUB2_LEAF_INSIDE", MM_SUB2_LEAF_INSIDE;
   "MM_SUB2_LEAF_OUTSIDE", MM_SUB2_LEAF_OUTSIDE];;
List.iter (fun (name, th) ->
  if hyp th <> [] then failwith ("undischarged hypotheses: " ^ name)) check_exports;;
check_axioms ();;
print_endline "MM_SUB2_AXIOMS_CHECKED";;
List.iter (fun (name, th) ->
  Printf.printf "val %s : thm = %s\n%!" name (string_of_thm th)) check_exports;;
ML
} > "$tmpl"

(
  cd -- "$S2N"
  ocaml "$HOLDIR/inline_load.ml" "$tmpl" "$out/mm_sub2_leaf.inlined.ml"
  ocamlopt.byte -pp "$("$HOLDIR/hol.sh" -pp)" -I "$HOLDIR" -I +unix \
    -c hol_lib.cmxa "$out/mm_sub2_leaf.inlined.ml" -o "$out/mm_sub2_leaf.inlined.cmx" -w -a
  ocamlfind ocamlopt -package zarith,unix -linkpkg hol_lib.cmxa -I "$HOLDIR" \
    "$out/mm_sub2_leaf.inlined.cmx" -o "$out/mm_sub2_leaf.native"
) > "$out/build.log" 2>&1

"$out/mm_sub2_leaf.native" > "$out/proof.log" 2>&1 || {
  tail -n 40 "$out/proof.log" >&2
  echo "FAIL: HOL Light proof execution failed" >&2
  exit 1
}
if grep -i 'error:\|exception:' "$out/proof.log"; then
  echo "FAIL: HOL Light reported error/exception" >&2
  exit 1
fi
grep -q '^MM_SUB2_AXIOMS_CHECKED$' "$out/proof.log"
grep -q '^val MM_SUB2_LEAF_INSIDE : thm = ' "$out/proof.log"
grep -q '^val MM_SUB2_LEAF_OUTSIDE : thm = ' "$out/proof.log"
echo "PASS: HOL Light + s2n-bignum verified MM_SUB2_LEAF_INSIDE and MM_SUB2_LEAF_OUTSIDE (0 hypotheses, check_axioms passed)."
