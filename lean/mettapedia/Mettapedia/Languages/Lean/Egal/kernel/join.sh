#!/usr/bin/env bash
# One root, four results kept apart.
#
#   kernel/join.sh [ROOT [OTHER]]   (default: List.Perm.length_eq, with Nat.add_zero for the
#                                    twin of (b))
#
#   (a) Lean's own proof of ROOT, exported by lean4export and checked by a Lean kernel, on its
#       fast route and on its verified route;
#   (b) the statement read from Lean, proved in Egal by the reading's own theorem: the reading's
#       document (the one ../check.sh hands to both checkers) is checked in the Megalodon kernel
#       of CeTTa, and its theorem must state what the claim that (c) proves states;
#   (c) Lean's proof translated into the same kernel from Lean's proof term alone (translate.sh);
#   (d) the proof rewritten to cite the lemmas the grammar of proofs proposed (the library that
#       Transport/check.sh library compiles: Cited.«ROOT», or Back.«ROOT» in a library that rewrote
#       the proof as MeTTa read it), exported and checked by the same Lean kernel.
#
# Each route has a twin that must be refused: in (a) and (d) the root's proof is replaced by the
# proof of another statement of the same export; in (b) OTHER's theorem is offered for ROOT's
# claim; in (c) the root is translated from a proof of True.  The four results are reported side by
# side and never merged: a checked proof, a proof of the translated statement, a translated
# derivation and a checked proposal answer different questions.
#
#   LEAN_CHECK   a Lean kernel's command line: --explain FILE (the file's last declaration is its
#                root, as lean4export writes it last), --verified-tcalc
#                                                    (default: lean_tcalc_native on PATH, Lean's
#                                                    kernel as tcalc rules, fast and on the verified core)
#   LEAN4EXPORT  the exporter                        (default: lean4export on PATH)
#   LIBRARY      the directory holding the compiled library module (library.olean), as
#                Transport/check.sh library leaves it in its WORK
#   CETTA, WORK  as for translate.sh
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
project=$(cd "$here/../../../.." && pwd)
data=$project/artifacts/lean-declarations/transport
root=${1:-List.Perm.length_eq}
other=${2:-Nat.add_zero}
fail() { echo "FAIL $*"; exit 1; }
check=$(command -v "${LEAN_CHECK:-lean_tcalc_native}") || fail "no Lean kernel: ${LEAN_CHECK:-lean_tcalc_native}"
export4=$(command -v "${LEAN4EXPORT:-lean4export}") || fail "no exporter: ${LEAN4EXPORT:-lean4export}"
[ -n "${LIBRARY:-}" ] && [ -f "$LIBRARY/library.olean" ] || fail "LIBRARY must hold library.olean (Transport/check.sh library, its WORK)"
if [ -n "${WORK:-}" ]; then
  work=$WORK; mkdir -p "$work"
else
  work=$(mktemp -d "${TMPDIR:-/tmp}/lean-join.XXXXXX")
  trap 'rm -rf -- "$work"' EXIT
fi

# A theorem's proof replaced by the proof of another statement of the same export (same level
# parameters, another type): the twin of a checked proof.
corrupt() {
  python3 - "$1" "$2" "$3" <<'EOF'
import json, sys
src, dst, root = sys.argv[1:4]
rows = [json.loads(l) for l in open(src)]
# a name is its components; a component with dots is written between guillemets
def components(text):
    out, cur, quoted = [], "", False
    for ch in text:
        if ch == "«": quoted = True
        elif ch == "»": quoted = False
        elif ch == "." and not quoted: out.append(cur); cur = ""
        else: cur += ch
    return tuple(out + [cur])
names = {0: ()}
for r in rows:
    if "in" in r:
        s = r.get("str") or r.get("num")
        part = s["str"] if "str" in r else s["i"]
        names[r["in"]] = names[s["pre"]] + (part,)
thms = [r["thm"] for r in rows if "thm" in r]
target = next(t for t in thms if names.get(t["name"]) == components(root))
donor = next((t for t in thms if t is not target and t["levelParams"] == target["levelParams"]
              and t["type"] != target["type"]), None)
if donor is None:
    sys.exit("no proof of another statement with the same level parameters")
target["value"] = donor["value"]
with open(dst, "w") as out:
    for r in rows: out.write(json.dumps(r, separators=(",", ":")) + "\n")
print(".".join("«" + c + "»" if "." in str(c) else str(c) for c in names[donor["name"]]))
EOF
}

# A Lean kernel's verdict on FILE, whose last declaration is ROOT, in its fast and its verified
# mode: accepted by both, the root named as it should be and its statement and proof hashed, the
# two modes reporting different backends (one engine checking twice is not a second check); the
# twin refused by both.
kernel() {
  local tag=$1 file=$2 name=$3 mode out donor
  for mode in fast verified; do
    out=$work/$tag.$mode.json
    if [ $mode = fast ]; then "$check" --explain "$file" > "$out" 2>&1 || fail "($tag) $mode: $(head -c 300 "$out")"
    else "$check" --verified-tcalc --explain "$file" > "$out" 2>&1 || fail "($tag) $mode: $(head -c 300 "$out")"; fi
    python3 - "$out" "$name" <<'EOF' || fail "($tag) $mode: not accepted for its root"
import json, sys
j = json.loads(open(sys.argv[1]).read().splitlines()[0])
want = sys.argv[2].replace("«", "").replace("»", "")
ok = j.get("verdict") == "accepted" and j.get("root") == want and j.get("root_type_hash") and j.get("root_proof_hash")
sys.exit(0 if ok else f"{j.get('verdict')} {j.get('root')} {j.get('root_type_hash')}")
EOF
  done
  donor=$(corrupt "$file" "$work/$tag.twin.ndjson" "$name") || fail "($tag) no twin: $donor"
  for mode in "" --verified-tcalc; do
    if "$check" $mode "$work/$tag.twin.ndjson" > "$work/$tag.twin.out" 2>&1; then
      fail "($tag) the twin (the proof of $donor) was accepted${mode:+ by $mode}"
    fi
  done
  python3 - "$work/$tag.fast.json" "$work/$tag.verified.json" "$donor" <<'EOF' || fail "($tag) the verified mode ran the fast mode's backend"
import json, sys
j, v = (json.loads(open(p).read().splitlines()[0]) for p in sys.argv[1:3])
fast, verified = j.get("checker_backend"), v.get("checker_backend")
if not fast or not verified or fast == verified:
    sys.exit(f"  both modes report the backend {fast!r}: no second kernel ran")
lemmas = sorted(d for d in j.get("dependencies", []) if d.startswith("Back.lemma_"))
print(f"  accepted by {fast} and by {verified}; statement {j['root_type_hash']}, proof {j['root_proof_hash']}, "
      f"{j['decl_count']} declarations, axioms {j.get('axioms', [])}"
      + (f"; cites {len(lemmas)} mined lemmas" if lemmas else ""))
print(f"  twin refused by both: the proof of {sys.argv[3]} in its place")
EOF
}

imports=$(grep -v -E '^(#|$)' "$data/modules.txt" | awk '{print $2}' | tr '\n' ' ')

echo "(a) Lean's proof of $root, checked by a Lean kernel"
(cd "$project" && lake env "$export4" $imports -- "$root") > "$work/a.ndjson" || fail "(a) the export"
kernel a "$work/a.ndjson" "$root"

echo "(b) the statement read from Lean, proved in Egal; (c) Lean's proof translated into the kernel"
WORK=$work/translate "$here/kernel/translate.sh" "$root" > "$work/translate.log" 2>&1 || { tail -5 "$work/translate.log"; fail "(c) the proof translation"; }
grep -q "^  (TRANSLATED $root " "$work/translate.log" || fail "(c) $root is not translated: $(grep "$root" "$work/translate.log" | head -1)"
# The reading's document in place of the transport target's, outside transport mode (which sets
# the reading's own proofs aside).
mkdir -p "$work/core"
{ sed -e '/^!(translate:root /d' -e '/^!(case (tr:enter)/d' \
      -e 's|^!(case (egal:open-parts \("[^"]*"\) \("[^"]*"\) "[^"]*" ([^)]*))|!(case (egal:open \1 \2 "'"$work/core"'")|' \
      "$work/translate/translate.metta"
  cat <<'EOF'
(= (join:stated $c $doc)
   (case (mg:try-convertible (egal:theory) (mg:empty-context) (egal:proposition $doc) (tr:claim $c))
     ((True (println! (STATED $c $doc)))
      (False (println! (NOT-STATED $c $doc)))
      ($other (println! (STATED-ERROR $c $doc $other))))))
EOF
  printf '!(join:stated %s (format-args "{}_proof" ((egal %s))))\n' "$root" "$root"
  printf '!(join:stated %s (format-args "{}_proof" ((egal %s))))\n' "$root" "$other"
} > "$work/stated.metta"
cetta=$(command -v "${CETTA:-cetta}") || fail "no CeTTa binary"
grep -q '^!(case (egal:open "' "$work/stated.metta" || fail "(b) the reading's document was not put in place"
"$cetta" --lang petta "$work/stated.metta" "$work/core" > "$work/stated.out" 2> "$work/stated.err" \
  || { tail -5 "$work/stated.err"; fail "(b) the kernel's run"; }
grep -q '^(session verified)' "$work/stated.out" || fail "(b) the reading's document is not verified: $(grep '^(session' "$work/stated.out")"
stated=$(grep -E "^\((NOT-)?STATED(-ERROR)? $root " "$work/stated.out" || true)
[ "$(grep -c '^(STATED ' <<< "$stated")" = 1 ] && grep -q "^(STATED $root " <<< "$stated" || fail "(b) $stated"
grep -q "^(NOT-STATED $root " <<< "$stated" || fail "(b) the twin: $other's theorem was taken for $root's claim"
echo "  stated: $(sed -n 's/^(STATED [^ ]* \(.*\))$/\1/p' <<< "$stated") states the claim read from Lean"
echo "  twin refused: $other's theorem does not state it"
echo "  translated: $(grep "(TRANSLATED $root " "$work/translate.log" | sed 's/.*TRANSLATED [^ ]* \(.*\))/\1/') from Lean's proof term alone"
grep -q '^  controls: no translated root' "$work/translate.log" && echo "  twin refused: no root is translated from a proof of True" || fail "(c) the control"

echo "(d) the proof rewritten to cite the lemmas MeTTa proposed, checked by a Lean kernel"
lean_path=$(cd "$project" && lake env printenv LEAN_PATH)
cited="Cited.«$root»"
(cd "$project" && LEAN_PATH="$LIBRARY:$lean_path" "$export4" library -- "$cited") > "$work/d.ndjson" 2> "$work/d.err" \
  || { cited="Back.«$root»"
       (cd "$project" && LEAN_PATH="$LIBRARY:$lean_path" "$export4" library -- "$cited") > "$work/d.ndjson" || fail "(d) the export"; }
kernel d "$work/d.ndjson" "$cited"
echo "PASS"
