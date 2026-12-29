#!/usr/bin/env python3
"""Compare exported Megalodon questions, native stores and work limits with Lean.

Build Mettapedia.Validation.Megalodon.RecordedComparison and ComparisonTextControls first.
Run with the path to the CeTTa executable.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

import check_comparison as compare
from check_native_word_delivery import capture_run

PACKAGE = compare.HERE.parents[1] / "lean/mettapedia"
# The left and right terms appear in source and kernel notation. This keeps
# the expected question independent of the text produced by the generator.
P = ('"Prim"(p)', "(.prim .z)")
Q = ('"Prim"(pp)', "(.prim (.s .z))")
ID = ('"Named"(d)', "(.named .nil)")
UNDEFINED = ('"Named"(do)', "(.named (.o .nil))")
X = ("#0", "(.db .z)")
T = ("#0", "(.var .z)")
OUTER_X = ("#1", "(.db (.s .z))")
OUTER_T = ("#1", "(.var (.s .z))")


def app(f, a):
    return f'"App"({f[0]}, {a[0]})', f"(.app {f[1]} {a[1]})"


def lam(b):
    return f'"Lam"("Prop", ^.{b[0]})', f"(.lam .prop {b[1]})"


def type_app(f, a):
    return f'"TypeApp"({f[0]}, {a[0]})', f"(.typeApp {f[1]} {a[1]})"


def type_lam(b):
    return f'"TypeLam"(^.{b[0]})', f"(.typeLam {b[1]})"


def type_all(body):
    return f'"TypeAll"(^.{body[0]})', f"(.typeAll {body[1]})"


def term_all(body):
    return f'"All"("Prop", ^.{body[0]})', f"(.all .prop {body[1]})"


CASES = [
    ("same", P, P, "yes"), ("distinct", P, Q, "no"), ("folded", UNDEFINED, ID, "no"),
    ("beta", app(lam(X), P), P, "yes"), ("unfold", app(ID, P), P, "yes"),
    ("term-eta", lam(app(P, X)), P, "yes"), ("term-eta-capture", lam(app(X, X)), P, "no"),
    ("type-eta", type_lam(type_app(P, T)), P, "yes"),
    ("type-eta-capture", type_lam(type_app(type_app(P, T), T)), P, "no"),
    ("term-eta-outer", lam(lam(app(app(P, OUTER_X), X))), lam(app(P, X)), "yes"),
    ("term-eta-inner", lam(lam(app(app(P, X), X))), lam(app(P, X)), "no"),
    ("type-eta-outer", type_lam(type_lam(type_app(type_app(P, OUTER_T), T))), type_lam(type_app(P, T)), "yes"),
    ("type-eta-inner", type_lam(type_lam(type_app(type_app(P, T), T))), type_lam(type_app(P, T)), "no"),
]

# These environments give the alias and its target independently stored
# declaration ranks. The source query and Lean kernel trie use the same ranks.
RANKS = {"sparse-ranks": (404, 910), "equal-ranks": (404, 404), "reverse-ranks": (910, 404)}
CASES += [(label, ID, UNDEFINED, "yes") for label in RANKS]

def imp(left, right):
    return f'"Imp"({left[0]}, {right[0]})', f"(.imp {left[1]} {right[1]})"


beta_p = app(lam(X), P)
keep_first = app(ID, P)
CASES += [
    ("shared-redex", imp(beta_p, beta_p), imp(P, P), "yes"),
    ("neutral-argument", app(P, app(lam(X), Q)), app(P, Q), "yes"),
    ("two-sides", imp(beta_p, P), imp(P, beta_p), "yes"),
    ("type-beta", type_app(type_lam(P), ('"Prop"', ".prop")), P, "yes"),
    ("term-under-type", type_lam(app(lam(X), P)), type_lam(P), "yes"),
    ("retry-common-head", app(keep_first, Q), app(keep_first, P), "yes"),
    ("mixed-binder-beta", type_all(term_all(app(lam(OUTER_X), P))), type_all(term_all(X)), "yes"),
    ("crossed-binder", imp(term_all(app(lam(P), X)), type_all(P)), imp(term_all(P), type_all(P)), "yes"),
]

CHECK = r'''
import Mettapedia.Validation.Megalodon.RecordedComparison
import Mettapedia.Languages.Megalodon.ComparisonTextControls
open Mettapedia.Languages.Megalodon.ComparisonText
open Mettapedia.Validation.Megalodon
open Mettapedia.GSLT.Compilation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Megalodon.RuleModuleBindings (Tm UNat)
open Mettapedia.Languages.Megalodon.AuthoredTerms (Spelling)
open Mettapedia.Languages.Megalodon.PlainConversion
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.ConversionEvidence (megalodonComp)
open EvaluationLocalWords.FiniteRounds (Scan begin_ stopped)
private def spelling : Spelling where
  name n := "d" ++ Controls.spelling.name n
  index i := "p" ++ Controls.spelling.index i
  name_injective _ _ eq := Controls.spelling.name_injective ((String.append_right_inj _).mp eq)
  index_injective _ _ eq := Controls.spelling.index_injective ((String.append_right_inj _).mp eq)

private def aliases (i j : Nat) : TermTrie :=
  .node (.defn (.arr .prop .prop) (.lam .prop (.db .z))) (UNat.ofNat i)
    (.node (.defn (.arr .prop .prop) (.named .nil)) (UNat.ofNat j) .nil .nil) .nil

private def constantFunction : TermTrie :=
  .node (.defn (.arr .prop (.arr .prop .prop)) (.lam .prop (.lam .prop (.db (.s .z))))) .z .nil .nil

private def records (path : String) : IO (List Atom) := do
  let .ok xs := Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource (← IO.FS.readFile path)
    | throw (IO.userError ("bad observation: " ++ path))
  return xs

private def checkStates (s : Scan) (i : Nat) : List Atom → Except String Unit
  | .expression (.symbol "state" :: facts) :: rest => do
    unless facts.Perm s.rows do throw s!"store differs at round {i}"
    let next := ProgramText.Execution.advance text.rules s
    if stopped Query.halts s next then
      unless rest.isEmpty do throw s!"extra states after the first terminal inspection {i}"
    else checkStates next (i+1) rest
  | _ => .error s!"missing or malformed state {i}"

private def verify (tt : TermTrie) (left right : Tm) (bit : Bool) (file trace outcome : String) (work : Nat) : IO Unit := do
  let script ← IO.FS.readFile file
  let expected := asked spelling tt Controls.top left right
  let some loaded := Query.read expected script | throw (IO.userError ("wrong question or initial store: " ++ file))
  unless loaded.allowance = work do throw (IO.userError "wrong requested budget")
  let .ok () := checkStates (begin_ loaded.initial) 0 (← records trace)
    | throw (IO.userError ("incorrect native trace: " ++ trace))
  let [.expression (.symbol "outcome" :: published)] ← records outcome | throw (IO.userError "expected one outcome")
  let result := Query.execute loaded
  let some final := result.outcome | throw (IO.userError "reference exhausted at the measured native budget")
  unless result.work = work && result.states = work && decide (final.Perm published) &&
      Query.readout result == .answer bit do throw (IO.userError "wrong final store, bit or meter")
  let early := Query.run (work-1) loaded.initial
  unless Query.readout early == .unknown && early.states = work && early.work = work-1 do
    throw (IO.userError "incorrect lower cutoff")
  let late := Query.run (work+1) loaded.initial
  unless late.work = work && late.outcome == result.outcome do throw (IO.userError "incorrect upper cutoff")
private def evidence (tt : TermTrie) (left right : Tm) (positive : Bool)
    (path trace plainTrace outcome : String) (work : Nat) : IO (Nat × Nat) := do
  let script ← IO.FS.readFile path
  let some q := Recording.read (asked spelling tt Controls.top left right) script
    | throw (IO.userError ("unqualified recorded question: " ++ path))
  unless q.allowance = work do throw (IO.userError "wrong recorded allowance")
  let traced ← records trace
  let plain ← records plainTrace
  let isEvent := fun a => ProgramText.Recording.head a == some Recording.tag
  unless traced.length = plain.length do throw (IO.userError "extra inspection in recording mode")
  for (x,y) in traced.zip plain do
    let .expression (.symbol "state" :: logged) := x | throw (IO.userError "bad recorded state")
    let .expression (.symbol "state" :: ordinary) := y | throw (IO.userError "bad ordinary state")
    unless (logged.filter (fun t => !isEvent t)).Perm ordinary do throw (IO.userError "recording changed a store round")
  let [.expression (.symbol "outcome" :: published)] ← records outcome | throw (IO.userError "missing recorded outcome")
  let report : EvaluationLocalWords.FiniteRounds.Meter := ⟨work,work,some published⟩
  let recovered := RecordedComparison.certify spelling tt Controls.top left right script report
  if !positive then
    unless recovered.isNone do throw (IO.userError "produced evidence for a negative comparison")
    let lie := {report with outcome := some (verdict yes :: (published.filter (· != verdict no)))}
    unless Query.readout lie == .answer true &&
        (RecordedComparison.certify spelling tt Controls.top left right script lie).isNone do
      throw (IO.userError "a changed verdict certified the original negative pair")
    return (0,0)
  let some receipt := recovered | throw (IO.userError ("could not reconstruct: " ++ path))
  let some independent := TypedSearch.reconstructAt spelling tt Controls.top left right script report receipt.uses.length
    | throw (IO.userError ("reference search could not reconstruct: " ++ path))
  unless independent.uses.length ≤ receipt.uses.length do throw (IO.userError "reference exceeded its primitive budget")
  unless (TypedSearch.withProposal [] spelling tt Controls.top left right published receipt.uses.length).isSome do
    throw (IO.userError "unguided source search missed the positive pair")
  if path.endsWith "/crossed-binder.record.tcalc" then
    let some [event] := Recording.events published | throw (IO.userError "expected a single scoped beta record")
    let position := [Mettapedia.Languages.Megalodon.ConversionEvidence.MegDir.impR,.typeAll]
    let wrong : List Explanation.Use := receipt.uses ++ [⟨event,true,position⟩,⟨event,false,position⟩]
    unless Explanation.follows (Controls.top.write spelling left) wrong == some (Controls.top.write spelling right) do
      throw (IO.userError "the raw path should replay at both kinds of binder")
    unless (Recording.checkUses spelling tt Controls.top left right wrong).isNone do
      throw (IO.userError "a type binder supplied a term variable")
    let some repaired := TypedSearch.withProposal wrong spelling tt Controls.top left right published wrong.length
      | throw (IO.userError "rejected mixed-scope advice blocked independent proof search")
    if repaired.uses == wrong then throw (IO.userError "the reported proof retained the out-of-scope intermediate")
  for row in published.filter isEvent do
    let .expression [tag,kind,l,r,_,.expression [.symbol "cell",first,rest]] := row
      | throw (IO.userError "unexpected firing record")
    let altered := Atom.expression [tag,kind,l,r,.grounded (.string "other firing"),.expression [.symbol "cell",first,rest]]
    unless (Recording.readEvent published altered).isNone do throw (IO.userError "renamed firing accepted")
    unless (Recording.readEvent (published.filter (· != first)) row).isNone do throw (IO.userError "missing ground read accepted")
    -- Equalize two declaration ranks while retaining both claimed table reads.
    -- The strict comparison guard alone must exclude this firing.
    if let .expression [_,_,_,_,.grounded (.string label),_] := row then
      if label.startsWith "first/Tm/" then
        let .expression [c,a,.expression [b,i,body]] :: .expression [_,d,.expression [_,_,body']] :: [] :=
            (match rest with
             | .expression [_,x,.expression [_,y,.symbol "nil"]] => [x,y]
             | _ => []) | throw (IO.userError "malformed ranked reads")
        let e1 := Atom.expression [c,a,.expression [b,i,body]]
        let e2 := Atom.expression [c,d,.expression [b,i,body']]
        let reads := EvaluationLocalWords.PortRules.cells [first,e1,e2]
        let forged := Atom.expression [tag,kind,l,r,.grounded (.string label),reads]
        unless (Recording.readEvent (e1 :: e2 :: published) forged).isNone do throw (IO.userError "false rank guard accepted")
  if path.endsWith "/retry-common-head.record.tcalc" then
    unless published.any (fun row => match row with
      | .expression [.symbol "comparison-fire",_,_,_,.grounded (.string "again/Tm"),_] => true
      | _ => false) do throw (IO.userError "missing joint unfolding after unequal spines")
  if path.endsWith "/shared-redex.record.tcalc" then
    let some [event] := Recording.events published | throw (IO.userError "expected one shared ground firing")
    unless receipt.uses.length == 2 && receipt.uses.all (fun u => u.event == event) &&
      ((receipt.uses.map (·.position)).Perm [[.impL],[.impR]]) do
      throw (IO.userError "shared equation did not justify both argument occurrences")
    for hint in [[⟨event,false,[.impL]⟩,⟨event,false,[.impR]⟩], [⟨event,false,[.impR]⟩,⟨event,false,[.impL]⟩]] do
      let some picked := TypedSearch.withProposal hint spelling tt Controls.top left right published 2
        | throw (IO.userError "a permitted proof order was refused")
      unless picked.uses == hint do throw (IO.userError "the two distinct proof orders were collapsed")
    unless (TypedSearch.fromRows spelling tt Controls.top left right published 1).isNone do
      throw (IO.userError "one equation use was charged for two occurrences")
  let C := megalodonComp (defsOfTermTrie tt)
  unless Mettapedia.Logic.TierZero.check (P := Mettapedia.Logic.TierZero.ComputedConversion.conversion C)
      [] receipt.article.1 receipt.article.2 (erase left,erase right) do throw (IO.userError "Tier-0 replay failed")
  unless !(Mettapedia.Logic.TierZero.check (P := Mettapedia.Logic.TierZero.ComputedConversion.conversion C)
      [] receipt.article.1.dropLast receipt.article.2 (erase left,erase right)) do throw (IO.userError "truncated article accepted")
  if left != right then
    let omitted := {report with outcome := some (published.filter (fun x => !isEvent x))}
    unless (RecordedComparison.certify spelling tt Controls.top left right script omitted).isNone do
      throw (IO.userError "nontrivial proof without recorded firings")
  let falseRecord := EvaluationLocalWords.Publication.form "comparison-fire" [.symbol "forged"]
  let corrupt := {report with outcome := some (falseRecord :: published)}
  unless (RecordedComparison.certify spelling tt Controls.top left right script corrupt).isNone do
    throw (IO.userError "malformed firing accepted")
  return (receipt.edges.length,receipt.article.1.length)

private def checkCertified (path : String) : IO Unit := do
  let script ← IO.FS.readFile path
  let p := Tm.prim .z
  let redex := Tm.app (.lam .prop (.db .z)) p
  let a := Tm.imp redex redex
  let b := Tm.imp p p
  match qualified : Recording.read (asked spelling Controls.one Controls.top a b) script with
  | none => throw (IO.userError "invalid certified question")
  | some q =>
    let meter := Recording.run q.allowance q.initial
    match done_ : meter.outcome with
    | none => throw (IO.userError "certified run exhausted")
    | some rows =>
      if yes_ : Query.readout meter = .answer true then
        let path := TypedDelivery.source_path qualified Controls.one_closed rfl rfl done_ yes_
        unless TypedDelivery.leastBudget spelling Controls.one Controls.top a b rows path = 2 do
          throw (IO.userError "the minimum source proof must use the shared firing twice")
        let some recovered := RecordedComparison.certify spelling Controls.one Controls.top a b script meter (some [])
          | throw (IO.userError "the public reader failed without a proposal")
        unless recovered.uses.length = 2 do throw (IO.userError "incorrect recovered proof")
        let uses := RecordedPaths.objectTranscript qualified done_ yes_
        unless uses.length = 2 && (Recording.checkUses spelling Controls.one Controls.top a b uses).isSome do
          throw (IO.userError "no shortest checked article on the shared contraction")
      else throw (IO.userError "certified run returned no")

private def checkEnvelope (path outcome : String) : IO Unit := do
  let script ← IO.FS.readFile path
  let [.expression (.symbol "outcome" :: published)] ← records outcome | throw (IO.userError "malformed public evidence")
  let p := Tm.prim .z
  let a := Tm.app (.lam .prop (.db .z)) p
  let some receipt := RecordedComparison.certify spelling Controls.one Controls.top a p script ⟨0,0,some published⟩
    | throw (IO.userError "public evidence failed Tier-0 replay")
  unless receipt.uses.length = 1 do throw (IO.userError "expected one beta step")
'''


def main(args):
    with tempfile.TemporaryDirectory(prefix="gslt-comparison-delivery-") as directory:
        workdir = Path(directory)
        job = compare.library(args) + f"(= (delivery-comparison) {compare.generate(compare.MEGALODON)})\n"
        recorded = compare.generate(compare.MEGALODON, record=True)
        job += f"(= (recorded-comparison) {recorded})\n"
        body = json.dumps('"Lam"("Prop", ^.#0)')
        job += f'(= (delivery-definitions) (LCons ("defined" (LCons "d" (LCons {body} LNil))) LNil))\n'
        for name, left, right, _ in CASES:
            path = workdir / (name + ".tcalc")
            definitions = "(delivery-definitions)"
            if name == "retry-common-head":
                const_body = json.dumps(lam(lam(OUTER_X))[0])
                definitions = f'(LCons ("defined" (LCons "d" (LCons {const_body} LNil))) LNil)'
            if name in RANKS:
                i, j = RANKS[name]
                alias = json.dumps(ID[0])
                definitions = (f'(LCons ("defined" {j} (LCons "do" (LCons {alias} LNil))) '
                               f'(LCons ("defined" {i} (LCons "d" (LCons {body} LNil))) LNil))')
            for target, selected in [(path, "delivery-comparison"), (path.with_suffix(".record.tcalc"), "recorded-comparison")]:
                job += (f'!(fs:write {json.dumps(str(target))} (tcalc:compare-question ({selected}) "Tm" '
                        f'{definitions} {json.dumps(left[0])} {json.dumps(right[0])} 1000))\n')
        api = (f'tcalc:compare-evidence {json.dumps(str(compare.MODULES / (compare.MEGALODON + ".module")))} '
               '"Conversion" "Computation" LNil (strategy "WeakHead") "Tm" (delivery-definitions)')
        envelope, rows = workdir / "evidence.tcalc", workdir / "evidence.out"
        job += (f'!(case ({api} {json.dumps(beta_p[0])} {json.dumps(P[0])} 1000) '
                f'(((tcalc:comparison-evidence $script $rows) (let $written (fs:write {json.dumps(str(envelope))} $script) '
                f'(fs:write {json.dumps(str(rows))} (repr (cons-atom outcome (gslt:list-to-tuple $rows)))))) ($x $x)))\n')
        for right, budget in [(Q, 1000), (P, 1)]:
            job += f'!(public-answer ({api} {json.dumps(P[0])} {json.dumps(right[0])} {budget}))\n'
        output, _ = compare.run(args, job, ".metta")
        for expected in ["no", "unknown"]:
            if f"(public-answer (compared {expected}))" not in output.splitlines():
                raise RuntimeError(f"public evidence API did not return {expected}: {output[-800:]}")
        lean = [CHECK, "open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands"]
        for index, (label, invalid) in enumerate(compare.nonlinear_tables()):
            bad = workdir / (label + ".module")
            bad.write_text(invalid)
            lean.append(f"namespace KeyCase{index}")
            lean.append(f'#module_tree {json.dumps(str(bad))} as Repeated{index}')
            lean.append(f'#guard (match EvaluationComparison.Theory.read Repeated{index}.library Repeated{index}.document '
                        '"Computation" "Conversion" "WeakHead" (fun _ => []) with '
                        '| .error msg => msg.contains "distinct key variables" | .ok _ => false)')
            lean.append(f"end KeyCase{index}")
        lean.extend(["#eval show IO Unit from do", "  let mut edges := 0", "  let mut nodes := 0"])
        lean.append(f'  checkEnvelope {json.dumps(str(envelope))} {json.dumps(str(rows))}')
        total = certificates = 0
        for name, left, right, want in CASES:
            path = workdir / (name + ".tcalc")
            if not path.is_file():
                raise RuntimeError(f"missing question {name}: {output[-800:]}")
            script = path.read_text()
            states, (count, paid, finished) = capture_run(args.cetta, path, 1000, "run")
            if not finished or paid != len(states) or count != paid or paid < 2:
                raise RuntimeError(f"unexpected run meter for {name}: {count}, {paid}, {finished}")
            if script.count("(budget 1000)") != 1:
                raise RuntimeError(f"expected a single authored budget for {name}")
            path.write_text(script.replace("(budget 1000)", f"(budget {paid})"))
            trace = path.with_suffix(".trace")
            trace.write_text("\n".join(states) + "\n")
            final, meter = capture_run(args.cetta, path, paid, "outcomes")
            early, early_meter = capture_run(args.cetta, path, paid-1, "outcomes")
            late, late_meter = capture_run(args.cetta, path, paid+1, "outcomes")
            if (meter != (paid, paid, True) or len(final) != 1 or f"(verdict {want})" not in final[0]
                    or early or early_meter != (paid, paid-1, False) or late != final or late_meter != meter):
                raise RuntimeError(f"incorrect native verdict or adjacent cutoffs for {name}")
            outcome = path.with_suffix(".out")
            outcome.write_text(final[0] + "\n")
            files = " ".join(json.dumps(str(p)) for p in (path, trace, outcome))
            env = "(aliases %d %d)" % RANKS[name] if name in RANKS else "Controls.one"
            if name == "retry-common-head":
                env = "constantFunction"
            lean.append(f'  verify {env} {left[1]} {right[1]} {str(want == "yes").lower()} {files} {paid}')
            instrumented = path.with_suffix(".record.tcalc")
            instrumented.write_text(instrumented.read_text().replace("(budget 1000)", f"(budget {paid})"))
            annotated, m = capture_run(args.cetta, instrumented, paid, "run")
            result, end_meter = capture_run(args.cetta, instrumented, paid, "outcomes")
            early_recorded, early_cost = capture_run(args.cetta, instrumented, paid-1, "outcomes")
            if m != meter or end_meter != meter or early_recorded or early_cost != early_meter:
                raise RuntimeError(f"recorded work or halt disagreed for {name}")
            watched, published = path.with_suffix(".record.trace"), path.with_suffix(".record.out")
            watched.write_text("\n".join(annotated) + "\n")
            published.write_text("\n".join(result) + "\n")
            evidence_files = " ".join(json.dumps(str(p)) for p in (instrumented, watched, trace, published))
            lean.append(f'  let (e,n) ← evidence {env} {left[1]} {right[1]} {str(want == "yes").lower()} {evidence_files} {paid}')
            lean.extend(["  edges := edges + e", "  nodes := nodes + n"])
            if want == "yes":
                certificates += 1
            total += paid
        # The executable check consumes the generated text, including its
        # settings. A rule or initial fact outside the pinned query is visible.
        script = (workdir / "same.tcalc").read_text()
        split = "(halt (verdict no))\n"
        prefix, after = script.split(split)
        entries = [line for line in after.splitlines() if line.strip()]
        permuted = workdir / "same-permuted.tcalc"
        permuted.write_text(prefix + split + "\n".join([entries[0], *reversed(entries)]) + "\n")
        original_count = len((workdir / "same.trace").read_text().splitlines())
        states, meter = capture_run(args.cetta, permuted, original_count, "run")
        outcomes, other_meter = capture_run(args.cetta, permuted, original_count, "outcomes")
        if meter != (original_count, original_count, True) or other_meter != meter:
            raise RuntimeError("reordering or duplicating initial facts changed the native work threshold")
        trace, final = permuted.with_suffix(".trace"), permuted.with_suffix(".out")
        trace.write_text("\n".join(states) + "\n")
        final.write_text("\n".join(outcomes) + "\n")
        lean.append(f'  verify Controls.one {P[1]} {P[1]} true {json.dumps(str(permuted))} '
                    f'{json.dumps(str(trace))} {json.dumps(str(final))} {original_count}')
        variants = {
            "forged-verdict": script + "(verdict yes)\n",
            "extra-rule": script + "(transform spoiler (read (unused)) (make (verdict no)))\n",
            "altered-rank": script.replace('(holds "defined" 0', '(holds "defined" 7'),
            "missing-halt": script.replace("(halt (verdict no))", ""),
            "altered-budget": re.sub(r"\(budget \d+\)", "(budget 0)", script),
            "huge-budget": re.sub(r"\(budget \d+\)", "(budget 9223372036854775808)", script),
            "absent-definition": "\n".join(l for l in script.splitlines() if not l.startswith("(holds ")),
            "wrong-mode": script.replace("(step every)", "(step one)"),
            "wrong-question": (workdir / "distinct.tcalc").read_text(),
        }
        for label, changed in variants.items():
            if changed == script:
                raise RuntimeError(f"ineffective mutation: {label}")
            path = workdir / (label + ".tcalc")
            path.write_text(changed)
            lean.append(f'  unless (Query.read (asked spelling Controls.one Controls.top {P[1]} {P[1]}) '
                        f'(← IO.FS.readFile {json.dumps(str(path))})).isNone do throw (IO.userError "{label}")')
        annotated = (workdir / "same.record.tcalc").read_text()
        recording_variants = {
            "wrong-emitted-law": annotated.replace('(make (comparison-fire "Beta"', '(make (comparison-fire "Eta"', 1),
            "seeded-record": annotated + "(comparison-fire forged)\n",
            "unrecorded-prefix": script,
        }
        for label, changed in recording_variants.items():
            if changed == annotated:
                raise RuntimeError(f"ineffective recording mutation: {label}")
            path = workdir / (label + ".tcalc")
            path.write_text(changed)
            lean.append(f'  unless (Recording.read (asked spelling Controls.one Controls.top {P[1]} {P[1]}) '
                        f'(← IO.FS.readFile {json.dumps(str(path))})).isNone do throw (IO.userError "{label}")')
        lean.append(f'  checkCertified {json.dumps(str(workdir / "shared-redex.record.tcalc"))}')
        lean.append('  IO.println s!"automatic transcripts: {edges} primitive firings, {nodes} Tier-0 nodes"')
        command = ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"]
        subprocess.run(command, cwd=PACKAGE, input="\n".join(lean) + "\n", text=True, check=True)
        print(f"PASS: {len(CASES)} source questions, {total} native snapshots, adjacent cutoffs, "
              f"{len(variants) + len(recording_variants)} refused query mutations; "
              f"{certificates} automatically reconstructed articles; reordered and duplicated inputs agree")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=lambda p: Path(p).resolve())
    parser.add_argument("--timeout", type=int, default=180)
    main(parser.parse_args())
