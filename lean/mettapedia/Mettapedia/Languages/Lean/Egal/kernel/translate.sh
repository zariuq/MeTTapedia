#!/usr/bin/env bash
# Lean's proofs translated into the Megalodon kernel of CeTTa.
#
#   kernel/translate.sh [ROOT ...]     (default: the roots of artifacts/lean-declarations/transport/lemma-roots.txt)
#
# The transport target's document (assembled as check-target.sh assembles it) is opened as a live
# kernel theory (session.metta), and each root theorem of the transport export is translated from
# Lean's own proof term (transport.metta).  A root is translated when the kernel's theorem states
# what the root's claim states: (TRANSLATED C NAME), with the theorem published as NAME;
# otherwise (UNTRANSLATED C WHY), and when WHY is a cited theorem that could not be translated, why it
# could not: (UNTRANSLATED C (cites D) (because WHY-D)); when the kernel refused a binder or an
# instance, its reason: (UNTRANSLATED C binder (because ..)); when a theorem the proof gave was not
# the goal, the goal: (UNTRANSLATED C restate (because TEXT)).
#
# The roots listed in ../targets/transport.translated, among the roots asked for, must be translated.
# Then the controls: each translated root is translated again from a proof of another statement
# (trivial, a proof of True), which must be refused: (CONTROL-OK C); a root whose claim is True
# itself is (CONTROL-SAME C).
#
#   CETTA   the CeTTa binary                 (default: cetta on PATH)
#   WORK    a directory to keep the work in  (default: a temporary one, removed afterwards)
#   SAVE    a path: the theory, with the translated theorems, saved there as a Megalodon library
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
project=$(cd "$here/../../../.." && pwd)
root=$(cd "$here/../../../../../.." && pwd)
cetta=${CETTA:-cetta}
data=$project/artifacts/lean-declarations/transport
preamble=$root/megalodon/examples/egal/PfgEAug2022Preamble.mgs
if [ -n "${WORK:-}" ]; then
  work=$WORK; mkdir -p "$work"
else
  work=$(mktemp -d "${TMPDIR:-/tmp}/lean-egal-translate.XXXXXX")
  trap 'rm -rf -- "$work"' EXIT
fi
fail() { echo "FAIL $*"; exit 1; }
listed() { [ -e "$here/targets/transport.$1" ] && grep -v -E '^[[:space:]]*(#|$)' "$here/targets/transport.$1" || true; }

if [ $# -gt 0 ]; then roots=("$@"); else mapfile -t roots < <(grep -v -E '^[[:space:]]*(#|$)' "$data/lemma-roots.txt"); fi

# The reader's inputs, as generate-target.sh prepares them.
CETTA=$cetta "$here/generate-target.sh" transport --inputs "$work/inputs" > "$work/inputs.log" 2>&1 \
  || { tail -5 "$work/inputs.log"; fail "the transport target's inputs"; }

# The document's files, in check-target.sh's order up to the functions.
mapfile -t prelude < <(listed prelude)
mapfile -t library < <(listed library)
if [ -e "$here/targets/transport.core" ]; then mapfile -t core < <(listed core)
else core=(Library/EqFacts.mg Numerals.mg Decidable.mg Library/NumeralDecisions.mg); fi
parts=(Library/Conversion.mg LeanInEgal.mg Library/Typing.mg Library/Digits.mg "${prelude[@]}"
       generated/transport/Families.mg "${core[@]}" "${library[@]}" generated/transport/Functions.mg)
quoted=$(printf '"%s" ' "${parts[@]}")

{ echo '!(import! &self megalodon)'
  echo '!(import! &self (library megalodon_equations))'
  cat "$work/inputs/families-in.metta" "$data/terms.metta" "$data/proofs.metta" "$work/inputs/answers.metta" \
      "$work/inputs/typing.metta" "$here/support.metta" "$here/generate.metta" "$here/interpret.metta"
  printf '(EgalProofLibraryRoot "%s")\n' "$here"
  cat "$here/kernel/session.metta" "$here/kernel/terms.metta"
  printf '!(case (egal:open-parts "%s" "%s" "%s" (%s)) (((LeanSession $verdict $summary) (println! (session $verdict))) ($other (println! (session $other)))))\n' \
    "$preamble" "$here" "$work" "$quoted"
  sed '/^!/,$d' "$here/kernel/check-statements.metta"
  cat "$here/kernel/typing.metta" "$here/kernel/invert.metta" "$here/kernel/rules.metta" \
      "$here/kernel/numerals.metta" "$here/kernel/compute.metta" "$here/kernel/transport.metta"
  # The evidence the session's computations keep has a space of its own, not the program's:
  # each change to the program's space is a change of the program.
  echo '!(let $own (egal:forget-computation) (println! (evidence (own-space))))'
  echo '!(let $ok (eq:init (egal:equality)) (println! (equality-laws $ok)))'
  echo '!(let $loaded (rules:open (egal:equality)) (println! (rules $loaded)))'
  # Without transport mode the prover holds the hand proofs of the very theorems translated.
  echo '!(case (tr:enter) (((TrMode (hands $h) (companions $k)) (println! (transport-mode $h $k))) ($bad (println! (transport-mode-failed $bad)))))'
  cat <<'EOF'
(= (translate:root $c)
   (case (translate:outcome $c)
     (((Untranslated $why $at)
       (case $why
         (((cites $cited) (println! (UNTRANSLATED $c $why (because $at))))
          (binder (println! (UNTRANSLATED $c $why (because $at))))
          (instantiate (println! (UNTRANSLATED $c $why (because $at))))
          (restate (println! (UNTRANSLATED $c $why (because (egal:text $at)))))
          ($other (println! (UNTRANSLATED $c $why))))))
      ($name
        (if (== (mg:try-convertible (egal:theory) (mg:empty-context)
                  (mg:proposition (mg:known-in (egal:theory) (mg:empty-context) $name)) (tr:claim $c)) True)
            (println! (TRANSLATED $c $name))
            (println! (UNTRANSLATED $c another-statement)))))))
; Each root's translation, timed: (TIME C SECONDS) after its outcome.
(= (translate:timed $c)
   (let* (($t0 (current-time)) ($done (translate:root $c)) ($t1 (current-time)))
     (println! (TIME $c (- $t1 $t0)))))
; A root's outcome is the session's: translated once, whether first as a root or as a theorem an
; earlier root cites.
(= (translate:outcome $c) (tr:theorem-name-transported (egal:equality) $c))
(= (translate:save $path)
   (case (mg:save-library (egal:theory) $path)
     (((Error $call $why) (println! (save-failed $why)))
      ($saved (println! (saved $saved))))))
(= (translate:control $c)
   (if (== (mg:try-convertible (egal:theory) (mg:empty-context) (tr:claim $c) (tr:claim trivial)) True)
       (println! (CONTROL-SAME $c))
       (case (tr:prove-with (egal:equality) $c (pcite trivial ()))
         (((Untranslated $why $at) (println! (CONTROL-OK $c)))
          ($thm (println! (CONTROL-TRANSLATED $c)))))))
EOF
  for r in "${roots[@]}"; do echo "!(translate:timed $r)"; done
  [ -n "${SAVE:-}" ] && printf '!(translate:save "%s")\n' "$SAVE"
} > "$work/translate.metta"

"$cetta" --lang petta "$work/translate.metta" "$work" > "$work/translate.out" 2> "$work/translate.err" \
  || { tail -5 "$work/translate.err"; fail "the translation run"; }
grep -q '^(session verified)' "$work/translate.out" || { grep '^(session' "$work/translate.out" | head -2; fail "the transport document is not verified"; }
grep -q '^(transport-mode [1-9]' "$work/translate.out" || grep -q '^(transport-mode [0-9]* [1-9]' "$work/translate.out" \
  || fail "transport mode set nothing aside: $(grep '^(transport-mode' "$work/translate.out")"
grep -E '^\((TRANSLATED|UNTRANSLATED) ' "$work/translate.out" | sed 's/^/  /'

done_roots=$(sed -n 's/^(TRANSLATED \([^ ]*\) .*/\1/p' "$work/translate.out")
for c in $(listed translated); do
  printf '%s\n' "${roots[@]}" | grep -qx -- "$c" || continue
  grep -qx -- "$c" <<< "$done_roots" || fail "$c is no longer translated"
done
echo "  translated $(wc -w <<< "$done_roots") of ${#roots[@]} roots from Lean's proof terms"
echo "  time in the roots: $(LC_ALL=C awk '/^\(TIME / {gsub(/\)/, "", $3); s += $3} END {printf "%.0f s", s}' "$work/translate.out"); slowest: $(sed -n 's/^(TIME \([^ ]*\) \([0-9.e-]*\))$/\2 \1/p' "$work/translate.out" | LC_ALL=C sort -rg | head -5 | LC_ALL=C awk '{printf "%s %.0f s; ", $2, $1}')"
if [ -n "${SAVE:-}" ]; then
  grep -q '^(saved ' "$work/translate.out" || fail "the theory was not saved: $(grep '^(save-failed' "$work/translate.out")"
  echo "  saved $SAVE: $(grep -c '^(Megalodon.theorem .*(tree ' "$SAVE") theorems as proof trees, $(grep -c '^(Megalodon.theorem .*(dag ' "$SAVE") as rows"
fi

# The controls: each translated root from a proof of True.
{ sed -e '/^!(translate:timed /d' -e '/^!(translate:save /d' "$work/translate.metta"
  for c in $done_roots; do echo "!(translate:control $c)"; done
} > "$work/controls.metta"
"$cetta" --lang petta "$work/controls.metta" "$work" > "$work/controls.out" 2> "$work/controls.err" \
  || { tail -5 "$work/controls.err"; fail "the controls' run"; }
if grep -q '^(CONTROL-TRANSLATED ' "$work/controls.out"; then fail "$(grep '^(CONTROL-TRANSLATED ' "$work/controls.out")"; fi
# a root whose claim is the control proof's own (True) has no control of this kind
[ "$(( $(grep -c '^(CONTROL-OK ' "$work/controls.out" || true) + $(grep -c '^(CONTROL-SAME ' "$work/controls.out" || true) ))" = "$(wc -w <<< "$done_roots")" ] || fail "a control did not run"
echo "  controls: no translated root is translated from a proof of another statement"
echo "PASS"
