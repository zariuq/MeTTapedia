#!/usr/bin/env bash
# Run the negative controls and compare each outcome with the expected one.
#
# Classification: calibration fixture.
#
#   tools/run_controls.sh CETTA WORK-DIRECTORY BOOL-TRUE-THM-ARTICLE
#
# 1. tests/negative_controls.metta: the controls on the kernel itself;
#    tests/definition_controls.metta: the controls on the owner's definitions.
# 2. tests/articles/*.art: seven articles written by hand, and
#    tests/articles/audit/*.art: the articles of an independent audit against
#    the OpenTheory source, each with what stock OpenTheory does as the
#    expected outcome, or "not replayable here" where this kernel's
#    identity of a constant with its name refuses what stock accepts.
# 3. BOOL-TRUE-THM-ARTICLE (OpenTheory's test/hol-light/bool-true-thm.art)
#    with one command altered: its refl made assume.  The original replays;
#    the altered one must fail its thm check at hol:ASSUME, whose term is no
#    proposition.
#
# Prints one line a control and "controls that differ: N"; N is the exit
# status.
set -u
cetta=$1
work=$2
original=$3
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$work"
different=0
check() { # name expected got
  if [ "$2" = "$3" ]; then echo "as expected  $1: $3"; else echo "DIFFERENT    $1: expected $2, got $3"; different=$((different + 1)); fi
}

out=$("$cetta" --lang petta --no-results "$here/operations.metta" "$here/kernel.metta" \
  "$here/logic/hol_rules.metta" "$here/tests/negative_controls.metta" 2>&1)
echo "$out" | grep '^(detail ' | sed 's/^/             /'
printf '!(import! &self str)\n' > "$work/str.metta"
definitions=$("$cetta" --lang petta --no-results "$here/operations.metta" "$here/kernel.metta" \
  "$here/logic/hol_rules.metta" "$work/str.metta" \
  "$here/logic/opentheory_extensions.metta" "$here/tests/definition_controls.metta" 2>&1)
while IFS= read -r line; do
  name=$(echo "$line" | sed 's/^(control \([^ ]*\) expected .*$/\1/')
  expected=$(echo "$line" | sed 's/^(control [^ ]* expected \(.*\) got .*)$/\1/')
  got=$(echo "$line" | sed 's/^(control [^ ]* expected .* got \(.*\))$/\1/')
  check "$name" "$expected" "$got"
done < <(printf '%s\n%s\n' "$out" "$definitions" | grep '^(control ')

article() { # file expected: "passed P of E" then "; REASON" for the first refusal
  name=$(basename "$1" .art)
  log=$("$here/tools/replay.sh" "$cetta" "$work" "$1" 2>&1)
  report=$(echo "$log" | grep '^(article ' | sed 's/.*(exports \([0-9]*\)) (passed \([0-9]*\)).*/passed \2 of \1/')
  reason=$(echo "$log" | grep '^(ot:error \|^(ot:thm-check-failed ' | head -1 | sed -n \
    -e 's/^(ot:error "[^"]*" (\([^ )]*\).*/error \1/p' \
    -e 's/.*node-did-not-fire [^ ]* \([^ ]*\) (premise \([0-9]*\).*/node-did-not-fire \1 premise \2/p' \
    -e 's/.*\(root-does-not-prove-the-goal\).*/\1/p' | head -1)
  check "article $name" "$2" "$report${reason:+; $reason}"
}
own=$here/tests/articles
article "$own/capture-avoided.art" "passed 1 of 1"
article "$own/capture-claimed.art" "passed 0 of 1; root-does-not-prove-the-goal"
article "$own/abs-free-in-hypothesis.art" "passed 0 of 1; node-did-not-fire hol:ABS premise 3"
article "$own/substitution-map.art" "passed 4 of 4"
article "$own/substitution-first-pair-claimed.art" "passed 0 of 1; root-does-not-prove-the-goal"
article "$own/operator-named-fun.art" "passed 1 of 1"
article "$own/operator-named-fun-applied.art" "passed 0 of 0; error appTerm-of-no-function"
audit=$here/tests/articles/audit
article "$audit/a-define-equality.art" "passed 0 of 1; error not-replayable-here"
article "$audit/b-escaped-dot-constant.art" "passed 0 of 1; root-does-not-prove-the-goal"
article "$audit/c-namespaced-constants.art" "passed 0 of 1; root-does-not-prove-the-goal"
article "$audit/ctl-namespaces.art" "passed 0 of 0; error variable-name-has-a-namespace"
article "$audit/d-namespaced-variable.art" "passed 0 of 0; error variable-name-has-a-namespace"
article "$audit/e-escaped-backslash-constant.art" "passed 0 of 1; root-does-not-prove-the-goal"
article "$audit/f-alpha-duplicate-hypotheses.art" "passed 0 of 1; error hypothesis-stated-twice"
article "$audit/g-abs-free-in-hypothesis.art" "passed 0 of 0"
article "$audit/h-define-twice.art" "passed 0 of 0; error not-replayable-here"
article "$audit/i-thm-weakening.art" "passed 1 of 1"
article "$audit/j-trans-non-equation.art" "passed 1 of 1"
article "$audit/k-version-7.art" "passed 0 of 1; error version-not-supported"
article "$audit/l-non-boolean-axiom.art" "passed 0 of 1; error axiom-is-no-proposition"
article "$audit/m-undefined-then-defined.art" "passed 0 of 1; error not-replayable-here"
article "$audit/n-operator-named-fun-versus-arrow.art" "passed 0 of 1; root-does-not-prove-the-goal"
article "$audit/o1-repeated-key-last.art" "passed 1 of 1"
article "$audit/o2-repeated-key-first.art" "passed 0 of 1; root-does-not-prove-the-goal"
article "$audit/o3-repeated-key-identity-last.art" "passed 1 of 1"
article "$audit/o4-unused-ill-typed-maplet.art" "passed 1 of 1"
article "$audit/o5-type-then-term-keys.art" "passed 2 of 2"
article "$audit/p-define-const-list-extra-hypothesis.art" "passed 0 of 0; error defineConstList-hypotheses-are-not-the-definitions"
cp "$original" "$work/bool-true-thm.art"
article "$work/bool-true-thm.art" "passed 1 of 1"
sed 's/^refl$/assume/' "$original" > "$work/bool-true-thm-altered.art"
changed=$(diff "$original" "$work/bool-true-thm-altered.art" | grep -c '^<')
check "altered article differs in one line" 1 "$changed"
article "$work/bool-true-thm-altered.art" "passed 0 of 1; node-did-not-fire hol:ASSUME premise 1"
echo "controls that differ: $different"
exit "$different"
