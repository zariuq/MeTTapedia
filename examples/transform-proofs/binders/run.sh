#!/usr/bin/env bash
# Builds the binder specimens, runs them on the native kernels, takes the source verdicts from Lean, Agda, Rocq,
# HOL4, Dedukti and Metamath, and prints the measurements.
#
#   ./run.sh             everything (then ./measure.sh for time and trusted lines, side by side)
#   WORKSPACE=...        the directory holding tcalc/, repos/ and Mettapedia/ (default: four levels up)
#
# Exit 0 when every proof is accepted and every control refused, natively and by the source tools.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
WS="${WORKSPACE:-$(cd "$HERE/../../../.." && pwd)}"
B="$HERE/build"
SRC="$B/src"
AGDA="${AGDA:-$WS/repos/agda-2.8.0.2/bin/agda}"
METAMATH="${METAMATH:-$WS/repos/metamath-exe/metamath}"
LEAN_ROOT="${LEAN_ROOT:-$HERE/../../../lean/mettapedia}"
bad=0
say() { printf '%s\n' "$*"; }
want() { # want <0|1 expected status> <label> <command...>
  local expected="$1" label="$2" got=0 status=0; shift 2
  "$@" >"$B/last.log" 2>&1 || status=$?
  if (( status == 126 || status == 127 || (status > 128 && status < 160) )); then
    say "  $label UNEXPECTED: checker failed to run (status $status)"
    bad=$((bad + 1)); return
  fi
  [ "$status" = 0 ] || got=1
  if [ "$got" = "$expected" ]; then printf '  %-62s %s\n' "$label" "$([ "$got" = 0 ] && echo accepted || echo refused)"
  else printf '  %-62s %s\n' "$label" "$([ "$got" = 0 ] && echo 'ACCEPTED (expected a refusal)' || echo 'REFUSED (expected acceptance)')"; bad=$((bad + 1)); fi
}

# a build that fails stops the run: a verdict of a program built before a change says nothing about it
mkdir -p "$B"
if ! make -s -C "$HERE" TCALC="$WS/tcalc" all >"$B/make.log" 2>&1; then
  grep -v 'lto-wrapper' "$B/make.log"
  say "binders: the build failed"
  exit 1
fi
grep -v 'lto-wrapper' "$B/make.log" || true
mkdir -p "$SRC" && cp "$HERE"/source/* "$SRC"/

say "== (c) scoped unknowns on the kernel's binder: reference kernel tcalc_ref.c"
"$B/scoped" || bad=$((bad + 1))
say
say "== (d) checked: the same proofs, the kernel's matcher only proposing; instance.h computes each instance"
"$B/checked" || bad=$((bad + 1))
say
say "== (a) nameless terms, substitution by clauses: reference kernel tcalc_ref.c with its binder layer"
"$B/clauses" || bad=$((bad + 1))
say
say "== (b) bound names with dependencies and separation guards: kernel tcalc.c through its Metamath Zero reader"
names() { cat "$HERE/names/theory.mmu" "$HERE/names/$1.mmu" >"$B/$1.mmu"; "$B/mm0_tcalc" "$B/$1.mmu" --proof-only; }
steps() { # steps <file> <label> <source steps>
  if out="$(names "$1" 2>&1)"; then
    printf 'names   %-22s accepted steps %3s  source steps %s\n' "$2" "$(printf '%s' "$out" | sed -n 's/.*(\([0-9]*\) steps).*/\1/p')" "$3"
  else printf 'names   %-22s REFUSED\n' "$2"; bad=$((bad + 1)); fi
}
refused() { if names "$1" >/dev/null 2>&1; then printf 'names     control: %-58s ACCEPTED\n' "$2"; bad=$((bad + 1)); else printf 'names     control: %-58s refused\n' "$2"; fi; }
steps p1 "1 beta, compound" 1;       refused p1-wrong-claim "1: the claim f (g a) a"
steps p2 "2 capture avoided" 2;      refused p2-captured-claim "2: the captured claim"
refused p2-binder-named-as-argument "2: the same proof, inner binder named as the argument"
steps p2-renamed "2 the same, renamed" 2
steps p3 "3 gen, inst" 3;            refused p3-wrong-claim "3: the claim inv (inv (inv a)) = inv b"
steps p4 "4 under a binder" 2;       refused p4-wrong-claim "4: the claim \\x. g x"
steps p5 "5 eta" 1;                  refused p5-not-eta "5: eta of \\x. h x x"
steps p6 "6 rewrite, motive" 2;      refused p6-other-occurrence "6: the other occurrence's motive proves the claim"
steps p7 "7 lemma cited twice" 4;    refused p7-captured "7: the captured claim all y. (\\x. g x) (k y) = g y"
refused p8-refl-only "8: refl of h a claimed as (\\x. h a x) = h a"
grep -v 'axiom eta' "$HERE/names/theory.mmu" | cat - "$HERE/names/p5.mmu" >"$B/p5-no-eta-law.mmu"
if "$B/mm0_tcalc" "$B/p5-no-eta-law.mmu" --proof-only >/dev/null 2>&1; then say "names     control: 8: eta in a theory without the law   ACCEPTED"; bad=$((bad + 1)); else printf 'names     control: %-58s refused\n' "8: the eta rule in a theory without the law"; fi
steps p9 "9 eta below z; exchange" 3
refused p9-dropped-binder "9: eta of \\z. \\x. x x (would become \\z. z)"
refused p9-one-after-the-other "9: the one-after-the-other reading (\\x. u) u = u"
steps p10 "10 transport, family" 1
steps p10-renamed "10 the same, renamed" 1
refused p10-captured-claim "10: the claim (v : B y) -> C v v"
refused p10-family-variable-caught "10: the family (v : B w) -> C v v, its variable caught"
refused p10-binder-named-as-family-variable "10: the family's binder named as the family's variable"
say "   lessons of the proof curriculum"
steps lean16 "L16 subst (3 theorems)" 3
refused lean16-capture-claim "L16: the substituted name is the inner binder's"
steps lessons-eta-beta "L14 eta; HOL06 beta" 2

say
say "== source verdicts"
lean_check() (cd "$LEAN_ROOT" && lean "$@")
in_source() (cd "$SRC" && "$@")
CUR="${CURRICULUM:-$HERE/../../../MettaKernel/Curriculum}"
want 0 "Lean: curriculum Lean/16_binders_debruijn.lean" lean_check "$CUR/Lean/16_binders_debruijn.lean"
want 1 "Lean: curriculum Lean/neg_binder_capture_claim.lean" lean_check "$CUR/Lean/neg_binder_capture_claim.lean"
want 0 "Lean: curriculum Lean/14_proof_irrelevance_eta.lean" lean_check "$CUR/Lean/14_proof_irrelevance_eta.lean"
cp "$CUR/Coq/ICL03_def_vs_prop_equality.v" "$SRC/ICL03.v"
want 0 "Rocq: curriculum Coq/ICL03_def_vs_prop_equality.v" in_source rocq c ICL03.v
want 0 "Lean: the proofs (Binders.lean)" lean_check "$SRC/Binders.lean"
grep -h 'depends on axioms' "$B/last.log" | sed 's/^/      /'
want 0 "Agda --safe --without-K: the proofs (Binders.agda)" "$AGDA" --no-libraries -i "$SRC" "$SRC/Binders.agda"
want 0 "Rocq: the proofs (Binders.v)" in_source rocq c Binders.v
want 0 "Rocq: congruence under a binder from a pointwise equation" in_source rocq c FunextRocq.v
grep -h -A1 '^Axioms' "$B/last.log" | sed 's/^/      /'
while IFS='|' read -r id lean agda rocq; do
  [[ -n "$id" && "$id" != '#'* ]] || continue
  n="${id%% *}"
  printf '%s\n' "$lean" | sed 's/ ; /\n/g' >"$SRC/$n.lean"
  { echo '{-# OPTIONS --safe --without-K #-}'; echo "module $n (D : Set) where"; echo 'open import Agda.Builtin.Equality'
    echo 'subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y'; echo 'subst P refl u = u'
    echo 'lemK : (t c : D) → (λ (_ : D) → t) c ≡ t'; echo 'lemK t c = refl'
    printf '%s\n' "$agda" | sed 's/ ; /\n/g'; } >"$SRC/$n.agda"
  { echo 'Section Neg.'; echo 'Variable D : Type.'; printf '%s\n' "$rocq"; echo 'End Neg.'; } >"$SRC/$n.v"
  want 1 "Lean: $id" lean_check "$SRC/$n.lean"
  want 1 "Agda: $id" "$AGDA" --no-libraries -i "$SRC" "$SRC/$n.agda"
  want 1 "Rocq: $id" in_source rocq c "$n.v"
done <"$HERE/source/negatives.txt"
# the quantifier lessons: the curriculum's own files, and Lean on each refused twin and its kept neighbour
want 0 "Lean: curriculum Lean/03_propositions.lean" lean_check "$CUR/Lean/03_propositions.lean"
cp "$CUR/Coq/ICL02_propositions_proofs.v" "$SRC/ICL02.v"
want 0 "Rocq: curriculum Coq/ICL02_propositions_proofs.v" in_source rocq c ICL02.v
MEG="${MEGALODON:-$WS/repos/megalodon-1.13/bin/megalodon}"
MEGPRE="${MEGALODON_PREAMBLES:-$WS/repos/megalodon-1.13/examples/egal}"
for mg in 01_basics 02_tactics 03_sets; do
  if [ -x "$MEG" ]; then
    pre=""; [ -f "$CUR/Megalodon/$mg.mg.pre" ] && pre="$(head -1 "$CUR/Megalodon/$mg.mg.pre" | tr -d '[:space:]')"
    if [ -n "$pre" ]; then want 0 "Megalodon: curriculum Megalodon/$mg.mg" "$MEG" -I "$MEGPRE/$pre" "$CUR/Megalodon/$mg.mg"
    else want 0 "Megalodon: curriculum Megalodon/$mg.mg" "$MEG" "$CUR/Megalodon/$mg.mg"; fi
  else say "  NOT RUN: Megalodon/$mg.mg (no megalodon at $MEG)"; fi
done
HOLDIR="${HOLDIR:-$WS/CakeML/HOL4}"
if [ -x "$HOLDIR/bin/Holmake" ] && command -v python3 >/dev/null 2>&1; then
  hol_sources() {
    HOLDIR="$HOLDIR" PYTHONPATH="$HERE/../curriculum" python3 -B - "$CUR/HOL" "$B" <<'PYTHON'
from pathlib import Path
import sys
import tempfile
from sources import holmake

hol = Path(sys.argv[1])
with tempfile.TemporaryDirectory(dir=sys.argv[2]) as output:
    work = Path(output)
    holmake([hol / "HOL04_higher_orderScript.sml"], work)
    for name, reason in [("neg_typeerror", "type error in function application"),
                         ("neg_unprovable", "unsolved goals")]:
        holmake([hol / "neg" / (name + "Script.sml")], work / name, expect=False, errors=(reason,))
PYTHON
  }
  want 0 "HOL4: HOL04 and both refusal controls" hol_sources
else say "  NOT RUN: HOL04 and its controls need Holmake and python3"; fi
while IFS='|' read -r id status lean; do
  [[ -n "$id" && "$id" != '#'* ]] || continue
  n="${id%% *}"
  printf '%s\n' "$lean" >"$SRC/$n.lean"
  want "$status" "Lean: $id" lean_check "$SRC/$n.lean"
done <"$HERE/source/quantifier-twins.txt"

say
say "== which behaviours are laws of a theory: the source tools"
want 1 "Dedukti: p : P (h a) used at P (\\x. h a x)" in_source dk check EtaByReflexivity.dk
want 0 "Dedukti --eta: the same file" in_source dk check --eta EtaByReflexivity.dk
want 0 "Dedukti: p : P (f (g a) (g a)) used at P ((\\x. f x x) (g a))" in_source dk check BetaByReflexivity.dk
mm() { in_source "$METAMATH" "read \"$1\"" 'verify proof *' 'exit' | tee "$B/mm.log" | grep -q 'violation' && return 1; grep -q 'All proofs in the database were verified' "$B/mm.log"; }
want 0 "Metamath: one variable for two variables of an axiom" mm same-variable.mm
want 1 "Metamath: the same, the axiom declaring them distinct" mm same-variable-distinct.mm
want 1 "Metamath Zero on tcalc.c: one bound variable for two" "$B/mm0_tcalc" "$SRC/same-variable.mmu" --proof-only

say
say "== lessons of the proof curriculum in CeTTa's tcalc language (lessons/)"
CETTA="${CETTA:-$WS/hyperon/cetta-megalodon-source-20261104/cetta}"
LOGIC="${LOGIC:-$HERE/../curriculum/logic.tcalc}"
L="$HERE/lessons"
R="$B/lessons_ref"
# Only the lesson atoms admitted by its theory enter CeTTa, all as (put ...) data.
# A refusal by the loader and a proof search that finishes without a proof are separate controls.
run_lesson() {
  local l="$1" file="$B/$1.tcalc" steps status
  shift
  if ! cat "$@" >"$file"; then
    say "  $l UNEXPECTED: cannot assemble theory"; bad=$((bad + 1)); return 1
  fi
  if "$R" --emit-lesson "$@" --lesson "$L/$l.tcalc" >>"$file" 2>"$B/$l.load"; then
    if out="$("$CETTA" --lang tcalc --profile 'step=every;observe=outcomes' "$file" 2>&1)" &&
       grep -q '^[(]explored .*(finished true)' <<<"$out" &&
       steps="$("$CETTA" --lang tcalc --profile 'step=one;observe=run' "$file" 2>&1)" &&
       grep -q '^[(]explored .*(finished true)' <<<"$steps"; then
      firings=$(($(grep -c '^(state ' <<<"$steps") - 1))
      if [ "$firings" -ge 0 ]; then return 0; fi
    fi
    say "  $l UNEXPECTED: CeTTa did not complete both observations"
  else
    status=$?
    say "  $l UNEXPECTED: lesson failed to load ($status): $(head -1 "$B/$l.load")"
  fi
  bad=$((bad + 1)); return 1
}
squeeze() { tr -s ' \t\n' ' ' | sed 's/^ //; s/ $//'; }
# the term of the lesson's own (prove NAME TERM HOW) or (claim NAME TERM PROOF), and the whole form
claim_of() { grep -v '^ *;' "$1" | squeeze | awk -v part="$2" '{
  at = match($0, /\((prove|claim) /); if (!at) exit; s = substr($0, at); depth = 0; field = 0; start = 0
  for (i = 1; i <= length(s); i++) { c = substr(s, i, 1)
    if (c == "(") { depth++; if (depth == 2 && !start) start = i }
    else if (c == ")") { depth--; if (depth == 1 && start && field == 2) { term = substr(s, start, i - start + 1); start = 0; field = 3 }
                         if (depth == 0) { whole = substr(s, 1, i); break } }
    else if (c == " " && depth == 1) { field++; if (field == 2) start = 0 } }
  print (part == "term" ? term : whole) }'; }
source_chars() { # characters of the lesson's statement and proof in its source file
  local row; row="$(grep "^$1|" "$L/sources.txt")"; [ -n "$row" ] || { echo '?'; return; }
  IFS='|' read -r _ file from to <<<"$row"
  sed -n "${from},${to}p" "$CUR/$file" | squeeze | wc -m; }
numbers() { # numbers <lesson> <proved names...>: a lesson about the indices themselves, nameless.tcalc alone
  local l="$1" out firings; shift
  run_lesson "$l" "$L/nameless.tcalc" || return
  got="$(printf '%s' "$out" | grep -o '(proved [a-z0-9-]*' | sed 's/(proved //' | sort -u | tr '\n' ' ')"
  want="$(printf '%s\n' "$@" | sort -u | tr '\n' ' ')"; [ $# = 0 ] && want=""
  if [ "$got" = "$want" ]; then
    printf '  %-34s %-8s %4s firings; learner %4s characters, source %s\n' "$l" "$([ -n "$want" ] && echo proved || echo refused)" \
      "$firings" "$(grep -v '^ *;' "$L/$l.tcalc" | grep -v '^(next' | squeeze | wc -m)" "$(source_chars "$l")"
  else printf '  %-34s UNEXPECTED: proved [%s], wanted [%s]\n' "$l" "$got" "$want"; bad=$((bad + 1)); fi
}
named() { # named <lesson> <shown|refused>: names on the surface; the claim shown back must be the learner's own
  local l="$1" expect="$2" term whole out firings
  run_lesson "$l" "$L/nameless.tcalc" "$LOGIC" "$L/quantifiers.tcalc" "$L/names.tcalc" || return
  term="$(claim_of "$L/$l.tcalc" term)"; whole="$(claim_of "$L/$l.tcalc" whole)"
  name="$(printf '%s' "$whole" | awk '{print $2}')"
  if printf '%s' "$out" | grep -q -F "(shown $name $term)"; then got=shown
  elif printf '%s' "$out" | grep -q "(shown $name "; then got='shown as another claim'; else got=refused; fi
  printf '%s' "$out" | grep -o "(nameless-[a-z]* $name .*" | awk '{d = 0; for (i = 1; i <= length($0); i++) { c = substr($0, i, 1); if (c == "(") d++; if (c == ")") { d--; if (d == 0) { print substr($0, 1, i); exit } } } }' >"$B/$l.nameless"
  if [ "$got" = "$expect" ]; then
    printf '  %-34s %-8s %4s firings; learner %4s characters, source %s\n' "$l" "$got" "$firings" \
      "$(printf '%s' "$whole" | wc -m)" "$(source_chars "$l")"
  else printf '  %-34s UNEXPECTED: %s, wanted %s\n' "$l" "$got" "$expect"; bad=$((bad + 1)); fi
}
same_claim() { # two lessons that differ in a bound name are given to the checker as one nameless claim
  if [ -s "$B/$1.nameless" ] && cmp -s "$B/$1.nameless" "$B/$2.nameless"; then
    printf '  %-34s the same nameless claim as %s: %s\n' "$2" "$1" "$(cat "$B/$1.nameless")"
  else printf '  %-34s UNEXPECTED: another nameless claim than %s\n' "$2" "$1"; bad=$((bad + 1)); fi
}
if [ -x "$CETTA" ] && [ -f "$LOGIC" ]; then
  numbers lean16-binders shift-keeps-bound-var-under-lam shift-moves-free-var-under-lam subst-hits-target \
          subst-skips-bound-var-under-lam subst-traverses-application
  numbers lean16-capture-claim-refused
  numbers index-negative-refused
  numbers index-not-a-number-refused
  named lean14-eta shown
  named lean14-eta-renamed shown
  same_claim lean14-eta lean14-eta-renamed
  named lean14-eta-refused refused
  named hol06-beta shown
  named icl03-beta shown
  named icl03-beta-refused refused
  say "   for all and exists (quantifiers.tcalc on the proof language of ../curriculum/logic.tcalc)"
  named lean03-exists-zero shown
  named lean03-exists-zero-renamed shown
  same_claim lean03-exists-zero lean03-exists-zero-renamed
  named lean03-exists-zero-refused refused
  named lean03-exists-elim shown
  named lean03-exists-elim-refused refused
  named hol04-pred-mono shown
  named megalodon01-truei shown
  named megalodon02-test-witness shown
  named megalodon03-subq-ref shown
  named megalodon03-subq-tra shown
  named capture-kept-apart shown
  named capture-refused refused
  named swap-exists-forall shown
  named swap-refused refused
  named renamed-variable-under-hypothesis shown
  named big-numbers-equal shown
  named big-numbers-apart-refused refused
  say "   a lesson that adds more than a lesson may (each proved a false claim before the check at load)"
  for l in index-as-constant-refused declared-compound-exists-forall-refused declared-compound-exists-escapes-refused \
           declared-compound-swap-refused declared-compound-function-refused declared-compound-beta-refused \
           number-bound-beta-refused number-bound-forall-refused number-bound-big-refused law-false-elimination-refused \
           table-binds-forall-refused table-binds-implies-refused table-successor-refused native-binder-index-refused; do
    "$R" --emit-lesson "$L/nameless.tcalc" "$LOGIC" "$L/quantifiers.tcalc" "$L/names.tcalc" \
      --lesson "$L/$l.tcalc" >"$B/$l.tcalc" 2>"$B/$l.load"
    if [ "$?" = 3 ] && [ ! -s "$B/$l.tcalc" ] && grep -q '^refused at load:' "$B/$l.load"; then
      printf '  %-42s refused when loaded: %s\n' "$l" "$(sed 's/^[^:]*:[^:]*:[0-9]*: //' "$B/$l.load")"
    else say "  $l UNEXPECTED: expected a refusal at load with no emitted facts"; bad=$((bad + 1)); fi
  done
else say "  NOT RUN: no CeTTa at $CETTA, or no proof language at $LOGIC"; fi

say
say "== the same lessons on the reference engine (lessons_ref.c), where binding is part of the step"
say "   clause rules: nameless.tcalc, quantifiers.tcalc, names.tcalc. scoped unknowns: scoped.tcalc, scoped-names.tcalc."
say "   firings are binding rules + logic.tcalc + naming rules; on the x86-64 images alone a lesson is shown or not."
fired() { printf '%s' "$1" | grep -o "(fired $2 [0-9]*" | awk '{print $3}'; }
verdict() { # verdict <output> <name> <term>
  if printf '%s' "$1" | grep -q -F "(shown $2 $3)"; then echo shown
  elif printf '%s' "$1" | grep -q "(shown $2 "; then echo 'shown as another claim'; else echo refused; fi; }
both() { # both <lesson> <shown|refused>: the lesson file as it is, under both rule forms
  local l="$1" expect="$2" term whole name o1 o2 g1 g2 v1 v2
  term="$(claim_of "$L/$l.tcalc" term)"; whole="$(claim_of "$L/$l.tcalc" whole)"
  name="$(printf '%s' "$whole" | awk '{print $2}')"
  o1="$("$R" "$L/nameless.tcalc" "$LOGIC" "$L/quantifiers.tcalc" "$L/names.tcalc" --lesson "$L/$l.tcalc" 2>&1)"
  o2="$("$R" "$L/scoped.tcalc" "$LOGIC" "$L/scoped-names.tcalc" --lesson "$L/$l.tcalc" 2>&1)"
  g1="$(verdict "$o1" "$name" "$term")"; g2="$(verdict "$o2" "$name" "$term")"
  if printf '%s' "$o1" | grep -q '^refused at load' && printf '%s' "$o2" | grep -q '^refused at load'; then
    if [ "$expect" = refused ]; then printf '  %-42s refused when loaded, under both rule forms\n' "$l"
    else printf '  %-42s UNEXPECTED: refused when loaded, wanted %s\n' "$l" "$expect"; bad=$((bad + 1)); fi
    return
  fi
  v1="$(verdict "$("$R" --backend vericore "$L/nameless.tcalc" "$LOGIC" "$L/quantifiers.tcalc" "$L/names.tcalc" --lesson "$L/$l.tcalc" 2>&1)" "$name" "$term")"
  v2="$(verdict "$("$R" --backend vericore "$L/scoped.tcalc" "$LOGIC" "$L/scoped-names.tcalc" --lesson "$L/$l.tcalc" 2>&1)" "$name" "$term")"
  if [ "$g1" = "$expect" ] && [ "$g2" = "$expect" ] && printf '%s' "$o1" | grep -q '(finished true)' &&
     printf '%s' "$o2" | grep -q '(finished true)'; then
    printf '  %-28s %-8s clause %3s+%3s+%3s, on the images %-10s scoped %3s+%3s+%3s, on the images %s\n' "$l" "$g2" \
      "$(( $(fired "$o1" nameless.tcalc) + $(fired "$o1" quantifiers.tcalc) ))" "$(fired "$o1" logic.tcalc)" \
      "$(fired "$o1" names.tcalc)" "${v1/refused/not shown};" "$(fired "$o2" scoped.tcalc)" "$(fired "$o2" logic.tcalc)" \
      "$(fired "$o2" scoped-names.tcalc)" "${v2/refused/not shown}"
  else printf '  %-28s UNEXPECTED: clause rules %s, scoped unknowns %s, wanted %s\n' "$l" "$g1" "$g2" "$expect"; bad=$((bad + 1)); fi
}
unchanged() { # unchanged <lesson of ../curriculum>: its proved rows with the scoped rules added are those without
  local f="$CURRICULUM/$1.tcalc" own with
  own="$("$R" "$CURRICULUM/rules.tcalc" "$LOGIC" "$f" 2>&1 | grep '^(proved ' | sort)"
  with="$("$R" "$CURRICULUM/rules.tcalc" "$LOGIC" "$L/scoped.tcalc" "$L/scoped-names.tcalc" "$f" 2>&1 | grep '^(proved ' | sort)"
  if [ -n "$own" ] && [ "$own" = "$with" ]; then printf '  %-28s proved, the same with the scoped rules added: %s\n' "$1" "$(printf '%s' "$own" | awk '{print $2}' | tr '\n' ' ')"
  else printf '  %-28s UNEXPECTED: [%s] alone, [%s] with the scoped rules\n' "$1" "$own" "$with"; bad=$((bad + 1)); fi
}
CURRICULUM="$(dirname "$LOGIC")"
if [ -x "$R" ] && [ -f "$LOGIC" ]; then
  both lean14-eta shown
  both lean14-eta-renamed shown
  both lean14-eta-refused refused
  both hol06-beta shown
  both icl03-beta shown
  both icl03-beta-refused refused
  both lean03-exists-zero shown
  both lean03-exists-zero-renamed shown
  both lean03-exists-zero-refused refused
  both lean03-exists-elim shown
  both lean03-exists-elim-refused refused
  both hol04-pred-mono shown
  both megalodon01-truei shown
  both megalodon02-test-witness shown
  both megalodon03-subq-ref shown
  both megalodon03-subq-tra shown
  both capture-kept-apart shown
  both capture-refused refused
  both swap-exists-forall shown
  both swap-refused refused
  both renamed-variable-under-hypothesis shown
  both big-numbers-equal shown
  both big-numbers-apart-refused refused
  for l in index-as-constant-refused declared-compound-exists-forall-refused declared-compound-exists-escapes-refused \
           declared-compound-swap-refused declared-compound-function-refused declared-compound-beta-refused \
           number-bound-beta-refused number-bound-forall-refused number-bound-big-refused law-false-elimination-refused \
           table-binds-forall-refused table-binds-implies-refused table-successor-refused native-binder-index-refused; do
    both "$l" refused
  done
  say "   a theory form's position past what an int holds, the file read as a theory file: refused, never cut short"
  position_refused() { # position_refused <position>
    printf '(binding-form fn %s)\n' "$1" >"$B/position-$1.tcalc"
    local out; out="$("$R" --check "$B/position-$1.tcalc" --lesson "$L/big-numbers-equal.tcalc" 2>&1)"
    if printf '%s' "$out" | grep -q -F "a position is a number from 1: $1"; then
      printf '  %-42s refused when read: a position is a number from 1\n' "position $1"
    else printf '  %-42s UNEXPECTED: %s\n' "position $1" "$(printf '%s' "$out" | head -1)"; bad=$((bad + 1)); fi
  }
  position_refused 4294967297
  position_refused 9223372036854775808
  say "   lessons of ../curriculum that use the proof language without a binder, read as they are"
  unchanged 04-propositions
  unchanged 06-elimination
  unchanged 11-natural-deduction
  unchanged 20-tactic-proofs
else say "  NOT RUN: no $R, or no proof language at $LOGIC"; fi

say
say "== the rules of the proof language are stated once, in Lean (TCalcSpec.ProofRules), and the two files are that text"
EMIT="$WS/tcalc/reference/lean/.lake/build/bin/tcalc_emit_proof_rules"
if [ -x "$EMIT" ]; then
  for f in derivations contexts; do
    if "$EMIT" "$f" | cmp -s - "$L/$f.tcalc"; then
      say "  $f.tcalc: as its Lean source writes it ($(grep -c '^(rule ' "$L/$f.tcalc") rules)"
    else say "  $f.tcalc: UNEXPECTED: not the text its Lean source writes"; bad=$((bad + 1)); fi
  done
else say "  NOT CHECKED: no $EMIT (lake build tcalc_emit_proof_rules in the engine's Lean specification)"; fi
# The kernel reads the two files' bytes, as they are now: their forms are the declarations and the rules'
# forms (TCalcSpec.ProofRules.FileText). The module is elaborated afresh
# because Lake does not track the files it reads.
SPEC="$WS/tcalc/reference/lean"
if [ -f "$SPEC/TCalcSpec/ProofRules/FileText.lean" ] && command -v lake >/dev/null 2>&1; then
  if (cd "$SPEC" && lake env lean TCalcSpec/ProofRules/FileText.lean) >"$B/filetext.log" 2>&1; then
    say "  both files, read in the kernel: the declarations and the rules' forms (TCalcSpec.ProofRules.FileText)"
  else say "  UNEXPECTED: the files read in the kernel are not the rules' forms (build/filetext.log)"; bad=$((bad + 1)); fi
else say "  NOT CHECKED: no TCalcSpec/ProofRules/FileText.lean in the engine's Lean specification, or no lake"; fi

say
say "== two theorems about the lambda-calculus, lambda being the engine's binder (lessons/stlc*.tcalc)"
say "   the rules: derivations.tcalc (induction and cases, no judgment named in it); contexts.tcalc (what a context is)"
CLOSED=("$L/stlc.tcalc" "$LOGIC" "$L/derivations.tcalc")
OPEN=("$L/stlc.tcalc" "$L/stlc-variables.tcalc" "$LOGIC" "$L/derivations.tcalc" "$L/contexts.tcalc")
theorem() { # theorem <lesson> <name> <proved|refused> <note> <theory files...>: the lesson file as it is
  local l="$1" name="$2" expect="$3" note="$4" out got; shift 4
  out="$("$R" "$@" --lesson "$L/$l.tcalc" 2>&1)"
  if printf '%s' "$out" | grep -q "^(proved $name)"; then got=proved; else got=refused; fi
  if [ "$got" = "$expect" ] && printf '%s' "$out" | grep -q '(finished true)'; then
    printf '  %-46s %-8s %4s firings (cases %s, contexts %s, proof language %s)  %s\n' "$l" "$got" \
      "$(printf '%s' "$out" | grep -o '(firings [0-9]*' | awk '{print $2}')" "$(fired "$out" derivations.tcalc)" \
      "$(v="$(fired "$out" contexts.tcalc)"; echo "${v:-0}")" "$(fired "$out" logic.tcalc)" "$note"
  else printf '  %-46s UNEXPECTED: %s, wanted %s\n' "$l" "$got" "$expect"; bad=$((bad + 1)); fi
}
if [ -x "$R" ] && [ -f "$LOGIC" ]; then
  say "   with the general rules alone (no variable can be assumed)"
  theorem stlc-preservation preservation proved "" "${CLOSED[@]}"
  theorem stlc-preservation-missing-case-refused preservation refused "" "${CLOSED[@]}"
  theorem stlc-preservation-not-smaller-refused preservation refused "" "${CLOSED[@]}"
  theorem stlc-preservation-wrong-premise-refused preservation refused "" "${CLOSED[@]}"
  theorem stlc-unique-types-without-context-refused unique_types refused "the abstraction case stays open" "${CLOSED[@]}"
  out="$("$R" "${CLOSED[@]}" "$L/stlc-beta-controls.tcalc" 2>&1)"
  if [ "$(printf '%s' "$out" | grep '^(proved ' | tr '\n' ' ')" = "(proved beta-kept-apart) " ]; then
    say "  the body at the argument below an inner binder: kept apart proved; captured and dropped refused"
  else say "  UNEXPECTED: the beta controls gave $(printf '%s' "$out" | grep '^(proved ' | tr '\n' ' ')"; bad=$((bad + 1)); fi
  say "   with a variable assumed in typed (stlc-variables.tcalc) and contexts.tcalc"
  theorem stlc-unique-types unique_types proved "" "${OPEN[@]}"
  theorem stlc-unique-types-no-variable-case-refused unique_types refused "" "${OPEN[@]}"
  theorem stlc-unique-types-not-smaller-refused unique_types refused "" "${OPEN[@]}"
  theorem stlc-unique-types-wrong-variable-refused unique_types refused "" "${OPEN[@]}"
  theorem stlc-unique-types-without-context-refused unique_types refused "" "${OPEN[@]}"
  theorem stlc-preservation preservation proved "the same text" "${OPEN[@]}"
  say "   attacks kept as controls (lessons/attacks/): the false theorem each one names is not proved"
  attack() { # attack <lesson> <false theorem> <theory files...>
    local l="$1" name="$2" out status=0; shift 2
    out="$("$R" "$@" --lesson "$L/attacks/$l-refused.tcalc" 2>&1)" || status=$?
    if grep -Fqx "(proved $name)" <<<"$out"; then
      printf '  %-34s UNEXPECTED: %s is proved\n' "$l" "$name"; bad=$((bad + 1))
    elif [ "$status" = 3 ] && grep -q '^refused at load:' <<<"$out"; then
      printf '  %-34s refused when loaded\n' "$l"
    elif [ "$status" = 0 ] && grep -q '^[(]explored .*(finished true)' <<<"$out"; then
      printf '  %-34s refused\n' "$l"
    else say "  $l UNEXPECTED: no verdict"; bad=$((bad + 1)); fi
  }
  attack ruled-out-by-no-solution beta-to-abs "${CLOSED[@]}"
  attack anti-preservation anti-preservation "${CLOSED[@]}"
  attack same-name-twice dup-first-ih "${CLOSED[@]}"
  attack list-as-name collide "${CLOSED[@]}"
  attack proof-as-name use-s-false "${CLOSED[@]}"
  attack theorem-as-name on-hyp-thm-name "${CLOSED[@]}"
  attack case-twice dup-arm-false "${CLOSED[@]}"
  attack shadowed-assumption ctx-shadow-false "${OPEN[@]}"
  attack let-to-abs let-to-abs "$L/languages/more-let-fix.tcalc" "$LOGIC" "$L/derivations.tcalc" "$L/contexts.tcalc"
  attack lcase-to-abs lcase-to-abs "$L/languages/more-lists.tcalc" "$LOGIC" "$L/derivations.tcalc" "$L/contexts.tcalc"
  attack rebound-name on-hyp-shadow-false "$L/languages/stlc-bool.tcalc" "$LOGIC" "$L/derivations.tcalc" "$L/contexts.tcalc"
  say "   a name is one symbol: a hypothesis named by a list, of two members or of ten, is none the proof can use"
  attack name-of-two-members named-by-two "${CLOSED[@]}"
  attack name-of-ten-members named-by-ten "${CLOSED[@]}"
  say "   intro and either bind one name, never a list, and the empty list is no name"
  BOOLV=("$L/languages/stlc-bool.tcalc" "$L/languages/stlc-bool-variables.tcalc" "$LOGIC" "$L/derivations.tcalc" "$L/contexts.tcalc")
  attack intro-binds-a-list tru-eq-fls-from-abs-typed "${BOOLV[@]}"
  attack either-binds-a-list tru-eq-fls-either "${BOOLV[@]}"
  attack empty-list-bound intro-empty "$L/languages/stlc-bool.tcalc" "$LOGIC" "$L/derivations.tcalc"
  attack empty-list-as-hypothesis empty-hyp "$L/languages/stlc-bool.tcalc" "$LOGIC" "$L/derivations.tcalc"
  attack engine-symbol-bound intro-engine-symbol "$L/languages/stlc-bool.tcalc" "$LOGIC" "$L/derivations.tcalc"
  say "   the same read as theory files, where no lesson check applies: the rules alone refuse them (the theorem"
  say "   being proved used on (F D) takes what F proves at the variable, not a hypothesis bound to those words)"
  rules_refuse() { # rules_refuse <file> <false theorem> <theory files...>: the file read as a theory file
    local l="$1" name="$2" out; shift 2
    out="$("$R" "$@" "$L/attacks/$l-refused.tcalc" 2>&1)"
    if printf '%s' "$out" | grep -q "^(proved $name)"; then
      printf '  %-34s UNEXPECTED: %s is proved\n' "$l" "$name"; bad=$((bad + 1))
    elif printf '%s' "$out" | grep -q '(finished true)'; then printf '  %-34s refused by the rules alone\n' "$l"
    else printf '  %-34s UNEXPECTED: the run did not finish\n' "$l"; bad=$((bad + 1)); fi
  }
  rules_refuse ih-at-a-bound-list-rules tru-eq-fls "$L/languages/stlc-bool.tcalc" "$L/languages/typecheck.tcalc" \
    "$LOGIC" "$L/derivations.tcalc" "$L/contexts.tcalc"
  rules_refuse either-at-a-bound-list-rules tru-eq-fls-either "${BOOLV[@]}"
  say "   a variable assumed in two judgments, and the induction hypothesis at a premise used on something"
  TOGETHER=("$L/languages/stlc-bool.tcalc" "$L/languages/typecheck.tcalc" "$LOGIC" "$L/derivations.tcalc" "$L/contexts.tcalc")
  stays_open() { # stays_open <lesson> <node> <theory files...>: the case at the node is not closed
    local l="$1" node="$2" out; shift 2
    if ! out="$("$R" "$@" --lesson "$L/attacks/$l-refused.tcalc" 2>&1)" ||
       ! grep -q '^[(]explored .*(finished true)' <<<"$out"; then
      say "  $l UNEXPECTED: no verdict"; bad=$((bad + 1))
    elif grep -Fqx "(closed $node)" <<<"$out"; then
      printf '  %-34s UNEXPECTED: the case %s is closed\n' "$l" "$node"; bad=$((bad + 1))
    else printf '  %-34s refused\n' "$l"; fi
  }
  not_marked() { # not_marked <lesson> <name> <theory files...>: no hypothesis of that name is marked inside
    local l="$1" name="$2" out; shift 2
    out="$("$R" "$@" --lesson "$L/attacks/$l.tcalc" 2>&1)"
    if printf '%s' "$out" | grep -q "^(marked .* $name)$"; then
      printf '  %-34s UNEXPECTED: %s is marked inside the derivation inducted on\n' "$l" "$name"; bad=$((bad + 1))
    elif printf '%s' "$out" | grep -q '(finished true)'; then printf '  %-34s %s is not marked inside\n' "$l" "$name"
    else printf '  %-34s UNEXPECTED: the run did not finish\n' "$l"; bad=$((bad + 1)); fi
  }
  attack together-second-assumption progress "${TOGETHER[@]}"
  not_marked together-second-not-inside dt "${TOGETHER[@]}"
  attack premise-named-use use-atom-false "${OPEN[@]}"
  attack premise-named-theorem thm-atom-false "${OPEN[@]}"
  attack premise-named-fst fst-atom-absurd "${OPEN[@]}"
  stays_open let-premise-at-a-term "(child (root let-nonvar) d T_Let)" "$L/languages/more-let-fix.tcalc" "$LOGIC" \
    "$L/derivations.tcalc" "$L/contexts.tcalc"
else say "  NOT RUN: no $R, or no proof language at $LOGIC"; fi

say
say "== the other theorems about typed languages (lessons/languages/), on derivations.tcalc and contexts.tcalc"
say "   each line: the lesson, its theorems proved, firings; then its wrong version, refused"
G="$L/languages"
KERNEL=("$LOGIC" "$L/derivations.tcalc" "$L/contexts.tcalc")
sweep() { # sweep <lesson> <wanted theorem> <theory files...>: proved, and its -refused twin not
  local l="$1" name="$2" out bad_out; shift 2
  out="$("$R" "$@" "${KERNEL[@]}" --lesson "$G/$l.tcalc" 2>&1)"
  bad_out="$("$R" "$@" "${KERNEL[@]}" --lesson "$G/$l-refused.tcalc" 2>&1)"
  if printf '%s' "$out" | grep -q "^(proved $name)" && printf '%s' "$out" | grep -q '(finished true)' &&
     ! printf '%s' "$bad_out" | grep -q "^(proved $name)" && printf '%s' "$bad_out" | grep -q '(finished true)'; then
    printf '  %-34s proved: %s %5s firings; wrong version refused\n' "$l" \
      "$(printf '%s' "$out" | grep '^(proved ' | sed 's/(proved \(.*\))/\1/' | tr '\n' ' ')" \
      "$(printf '%s' "$out" | grep -o '(firings [0-9]*' | awk '{print $2}')"
  else printf '  %-34s UNEXPECTED\n' "$l"; bad=$((bad + 1)); fi
}
if [ -x "$R" ] && [ -f "$LOGIC" ]; then
  sweep stlc-bool-canonical-forms canonical_forms_bool "$G/stlc-bool.tcalc"
  sweep stlc-bool-progress progress "$G/stlc-bool.tcalc"
  sweep stlc-bool-preservation preservation "$G/stlc-bool.tcalc"
  sweep stlc-bool-unique-types unique_types "$G/stlc-bool.tcalc" "$G/stlc-bool-variables.tcalc"
  sweep more-let-fix-preservation preservation "$G/more-let-fix.tcalc"
  sweep more-lists-preservation preservation "$G/more-lists.tcalc"
  sweep more-pairs-sums-preservation preservation "$G/more-pairs-sums.tcalc"
  if [ -n "${BINDERS_ALL:-}" ]; then sweep more-preservation preservation "$G/more.tcalc"
  else say "  more-preservation (all of it)      not run here (three minutes each way): BINDERS_ALL=1 ./run.sh"; fi
  sweep sub-inversion sub_inversion_arrow "$G/sub.tcalc"
  sweep typecheck-sound type_checking_sound "$G/stlc-bool.tcalc" "$G/typecheck.tcalc"
  sed 's/(more T_App (more T_Abs end))/(more T_App end)/' "$L/stlc.tcalc" >"$B/stlc-unlisted.tcalc"
  if "$R" --check "$B/stlc-unlisted.tcalc" "$LOGIC" "$L/derivations.tcalc" --lesson "$L/stlc-preservation.tcalc" >/dev/null 2>"$B/unlisted.load"; then
    say "  UNEXPECTED: a theory with a rule it does not list was accepted"; bad=$((bad + 1))
  else say "  a theory that gives a rule and does not list it: $(sed 's/^[^:]*:[^:]*:[0-9]*: //' "$B/unlisted.load")"; fi
else say "  NOT RUN: no $R, or no proof language at $LOGIC"; fi

say
say "== Megalodon's conversion on the binder step (megalodon-conversion/: 69 rules with binding built in, from 175)"
QUESTIONS="$HERE/../../../metta/gslt/tests/comparison/megalodon_questions.txt"
if [ -x "$R" ] && [ -f "$QUESTIONS" ] && command -v python3 >/dev/null 2>&1; then
  pilot="$(cd "$HERE/megalodon-conversion" && python3 port.py 2>&1 | tail -1 && python3 pilot.py 2>&1)"
  printf '%s\n' "$pilot" | sed 's/^/  /' | cut -c1-200
  printf '%s' "$pilot" | grep -q 'questions 115 | verdicts as Megalodon gave them: 115 |' || { say "  UNEXPECTED: not 115 of 115"; bad=$((bad + 1)); }
else say "  NOT RUN: no $R, or no questions at $QUESTIONS"; fi

say
say "== the reference kernel on terms with a loose index (open_terms.c), and the same through the check"
if ! (set -o pipefail; "$B/open_terms" | sed 's/^/  /'); then bad=$((bad + 1)); fi
if ! (set -o pipefail; "$B/open_terms_checked" | tail -1 | sed 's/^/  /'); then bad=$((bad + 1)); fi
# The same seven citations in the engine's Lean specification.
SPEC="$WS/tcalc/reference/lean"
if [ -d "$SPEC/.lake" ] && command -v lake >/dev/null 2>&1; then
  say "  in the Lean specification (OpenTerms.lean):"
  if ! (cd "$SPEC" && lake env lean "$HERE/OpenTerms.lean") >"$B/open_terms.log" 2>&1; then
    say "  UNEXPECTED: the open-term specification checks failed"; bad=$((bad + 1))
  fi
  sed 's/^/    /' "$B/open_terms.log"
else say "  NOT RUN: no built Lean specification at $SPEC"; fi
say
say "== the reference kernel on an unknown bare below a binder (bare_unknown.c)"
if ! (set -o pipefail; "$B/bare_unknown" | sed 's/^/  /'); then bad=$((bad + 1)); fi

say
if [ "$bad" = 0 ]; then say "binders: all proofs accepted, all controls refused"
else say "binders: $bad UNEXPECTED"; exit 1; fi
