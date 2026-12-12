#!/usr/bin/env python3
"""Run the structural evaluator emitted by Lean on the native Transform engine."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile


GSLT = Path(__file__).resolve().parents[1]
PACKAGE = GSLT.parents[1] / "lean/mettapedia"
EXAMPLES = GSLT / "examples/evaluation"

EXPORT = r'''
import Mettapedia.GSLT.Compilation.EvaluationFiniteValueSupport
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT
open Compilation.EvaluationStructuralValues
open LanguageDef.ModuleSource (Document)
open LanguageDef.ModuleSource.Printer (pattern)
open scoped LanguageDef.ModuleSource.Commands
'''

WRITER = r'''
private def output (lib : Compilation.ModuleProgram.Library) (d : Document)
    (theoryName key path : String) (queries : List (Pattern × Pattern × Bool)) : IO Unit := do
  let .ok p := compileLocal lib d key (some theoryName) | throw (IO.userError ("source refused " ++ key))
  let .ok ⟨code,out⟩ := lowerLocal lib d key [] (some theoryName) | throw (IO.userError ("lowering refused " ++ key))
  IO.FS.writeFile path (LanguageDef.ModuleSource.Printer.print code.module_)
  for (start,stop,expected) in queries do
    let whole := Physical.closedQuery p code out lib d (some theoryName) [] .nominal "Term" start stop
    let answers := FiniteSupport.validate p code out "Term" start 16 24
    let finite := FiniteSupport.typedQuery p code out "Term" start stop &&
      (match answers with | .agreement vs => decide (stop ∈ vs) == expected | _ => false)
    let cut := decide (FiniteSupport.validate p code out "Term" start 0 0 = .pending .both)
    let first := pattern [] (Compilation.EvaluationMachineLowering.load code.layout "Term" start)
    let last := pattern [] (Compilation.EvaluationMachineLowering.value code.layout "Term" stop)
    IO.println ("observation " ++ (Lean.toJson [path,code.sort,first,last,toString expected,toString whole,toString finite,toString cut]).compress)

private def atom (h : String) := Pattern.apply h []
private def tick := atom "Tick"
private def ok := atom "Ok"
private def leaf := atom "Leaf"
private def result (v : Pattern) := Pattern.apply "Result" [v]

private def wrongEvaluator : IO Unit := do
  let .ok p := compileLocal Words.library Words.document "StopAtTick" (some "data.Before")
    | throw (IO.userError "missing value-return source")
  let alternative := Mettapedia.GSLT.Control.AuthoredEvaluation.Named.StrategyBlock.structural
    "Compute" "data.Before" [("Ok",[])] (.seq [])
  let d := {Words.document with strategies := [alternative]}
  let .ok ⟨code,out⟩ := lowerLocal Words.library d "Compute" [] (some "data.Before")
    | throw (IO.userError "ordinary rewrite evaluator did not lower")
  unless FiniteSupport.validate p code out "Term" tick 16 24 = .disagreement {tick} {ok} do
    throw (IO.userError "failed to identify both wrong answers from the substituted evaluator")
  unless FiniteSupport.validate p code out "Term" tick 0 24 = .pending .source &&
      FiniteSupport.validate p code out "Term" tick 16 0 = .pending .target do
    throw (IO.userError "a one-sided work cutoff reported the wrong side")
#eval wrongEvaluator
'''


def verify(cetta, directory):
    q = json.dumps
    source = EXPORT
    for module, alias in [("LocalEvaluationWords", "Words"), ("BranchingPremises", "Branches"), ("RecursiveValues", "Data")]:
        source += f'#module_tree {q(str(EXAMPLES / (module + ".module")))} as {alias}\n'
    source += WRITER
    for alias, theory, key, queries in [
        ("Words", "data.Before", "StopAtTick", "[(tick,tick,true),(tick,ok,false)]"),
        ("Words", "data.Before", "ReturnTick", "[(tick,tick,true),(tick,ok,false)]"),
        ("Data", "Data", "RightFirst", '[(atom "Fork",ok,true),(atom "Fork",atom "Stuck",false)]'),
        ("Branches", "Branches", "LeafValue",
         '[(leaf,leaf,true),(leaf,ok,false),(.apply "Run" [leaf],result ok,true),'
         '(.apply "Run" [leaf],result (atom "Other"),true)]'),
    ]:
        path = str(directory / (key + ".module"))
        source += f'#eval output {alias}.library {alias}.document {q(theory)} {q(key)} {q(path)} {queries}\n'
    lean = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=PACKAGE,
                          input=source, text=True, capture_output=True)
    if lean.returncode:
        raise ValueError(lean.stdout + lean.stderr)
    requests = [json.loads(line.removeprefix("observation ")) for line in lean.stdout.splitlines()
                if line.startswith("observation ")]
    if len(requests) != 10:
        raise ValueError(f"expected ten emitted queries, got {len(requests)}")
    engine = cetta.parent / "lib/tcalc_gslt_observe.metta"
    job = [f'!(import! &self {q(str(engine))})']
    expected = ["true"]
    unqualified = []
    whole_count = 0
    for path, sort, first, last, answer, whole, finite, cut in requests:
        whole_count += whole == "true"
        if finite != "true" or cut != "true" or (Path(path).stem in {"StopAtTick", "ReturnTick"} and whole != "true"):
            unqualified.append(f"{Path(path).stem}: {first} -> {last} (whole={whole}, finite={finite}, cutoff={cut})")
        job.append(f'!(tcalc:gslt-observe (observe (target (term {q(last)})) (fuel 8000)) '
                   f'{q(path)} "" LNil {q(sort)} {q(first)} LNil)')
        expected.append("(observed yes)" if answer == "true" else "(observed no)")
    script = directory / "observe.metta"
    script.write_text("\n".join(job) + "\n")
    native = subprocess.run([cetta, script], cwd=cetta.parent, capture_output=True, text=True, check=True)
    got = native.stdout.splitlines()
    if got != expected:
        raise ValueError(f"expected {expected}, observed {got}\n{native.stderr}")
    if unqualified:
        raise ValueError("Native outcomes agreed, missing Lean qualifications: " + repr(unqualified))
    print(f"PASS: {len(requests)} queries on four Lean-emitted evaluators ran in native CeTTa. "
          f"The complete supports, low-budget controls and substituted-evaluator discrepancy all checked. "
          f"{whole_count} also passed whole-program qualification.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="gslt-value-root-") as work:
        verify(args.cetta.resolve(), Path(work))
