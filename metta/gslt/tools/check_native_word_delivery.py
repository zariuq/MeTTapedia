#!/usr/bin/env python3
"""Compare CeTTa's entire set-store traces and terminal work meter with Lean.

Build Mettapedia.GSLT.Compilation.EvaluationLocalWordSaturation first.
Run this script with the path to the native CeTTa binary.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
from types import SimpleNamespace

from check_native_word_plans import capture, quoted

HERE = Path(__file__).resolve().parents[1]
PACKAGE = HERE.parents[1] / "lean/mettapedia"
MODES = ("ByName", "ByValue", "HeadSpine", "Applicative", "Normal",
         "HybridNormal", "HybridApplicative")

CHECKER = r'''
open Mettapedia.GSLT.Compilation.EvaluationLocalWords
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
private def forms (file : String) : IO (List Atom) := do
  let .ok xs := Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource (← IO.FS.readFile file)
    | throw (IO.userError ("cannot parse " ++ file))
  return xs

private def compareStates (code : List Atom) (s : FiniteRounds.Scan) (index : Nat) :
    List Atom → Except String (Nat × List Atom)
  | [] => .error "missing terminal state"
  | .expression (.symbol "state" :: rows) :: rest => do
    unless rows.Perm s.rows do throw s!"store disagrees at round {index} ({rows.length} native, {s.rows.length} reference)"
    let next := FiniteRounds.advance code s
    let final := FiniteRounds.stopped [] s next
    if rest.isEmpty then
      unless final do throw s!"native stopped before stabilization at round {index}"
      return (index+1,s.rows)
    if final then throw s!"native continued past stabilization at round {index}"
    compareStates code next (index+1) rest
  | _ => .error "malformed state record"

private def checkCase (code : List Atom) (seedFile traceFile outcomeFile : String) (work : Nat) (delivered : Nat × List Atom) (negative : Bool) : IO Unit := do
  let [load] ← forms seedFile | throw (IO.userError "expected one load")
  let trace ← forms traceFile
  let [.expression (.symbol "outcome" :: published)] ← forms outcomeFile | throw (IO.userError "expected one outcome")
  let first := FiniteRounds.begin_ (NativeWork.preload code load)
  let (paid,terminal) ← match compareStates code first 0 trace with
    | .ok result => pure result
    | .error why => throw (IO.userError (traceFile ++ ": " ++ why))
  unless paid = work && decide (terminal.Perm published) do throw (IO.userError "terminal store or work count disagrees")
  unless delivered.1 = paid && decide (delivered.2.Perm published) do
    throw (IO.userError "total source-qualified runner disagrees with the native outcome")
  if negative then
    let bad := Atom.expression [.symbol "state",.symbol "unexpected"]
    unless (compareStates code first 0 (bad :: trace.tail)).isOk = false &&
        (compareStates code first 0 trace.dropLast).isOk = false do
      throw (IO.userError "an altered or truncated store trace was accepted")
'''

def capture_run(binary, program, limit, observe):
    env = dict(os.environ, CETTA_TCALC_SHORTCUTS="checked")
    result = subprocess.run([binary, "--lang", "tcalc", "--profile",
                             f"observe={observe};budget={limit}", program], check=True,
                            cwd=binary.parent, env=env, text=True, capture_output=True)
    lines = result.stdout.splitlines()
    if result.stderr or any("disagreed" in line for line in lines):
        raise ValueError(f"{program.name}: native execution reported {result.stderr or lines[-1]}")
    meter = re.fullmatch(r"\(explored \(states (\d+)\) \(work (\d+)\) \(finished (true|false)\) \(cycle false\)\)", lines[-1])
    if not meter or not lines[0].startswith("(interpretation "):
        raise ValueError(f"{program.name}: unexpected report {lines[-1:]}")
    data = lines[1:-1]
    tag = "state" if observe == "run" else "outcome"
    if any(not line.startswith(f"({tag} ") for line in data):
        raise ValueError(f"{program.name}: unexpected {observe} output")
    states, work, finished = meter.groups()
    return data, (int(states), int(work), finished == "true")


def numeral(n):
    return "(s " * n + "z" + ")" * n


def examples(swapped):
    # Pair the physical input with its source typing derivation. The latter
    # supplies the input to the total evaluator in the verified layout.
    def app(function, argument):
        (f, f_proof), (a, a_proof) = function, argument
        x, y = (a, f) if swapped else (f, a)
        return f'(ap "App" (cell {x} (cell {y} nil)))', f"(.apply {f_proof} {a_proof})"

    def lam(body):
        term, proof = body
        return f'(ap "Lam" (cell (lam none {term}) nil))', f"(.abs none {proof})"

    v = '(fv "a")', '(.free "a")'
    x = "(bv z)", "(.bound 0)"
    outer = "(bv (s z))", "(.bound 1)"
    identity = lam(x)
    inner = app(identity, identity)
    grower = lam(app(app(x, x), x))
    return [
        ("open", v, 0), ("beta", app(identity, v), 1),
        ("scoped", lam(app(lam(lam(outer)), x)), 1),
        ("nested", app(app(identity, inner), v), 2),
        ("growing", app(grower, grower), 2),
    ]


def check_layout(binary, workdir, swapped):
    layout = "reordered" if swapped else "declared"
    work = workdir / layout
    work.mkdir()
    module = HERE / "examples/evaluation/LocalEvaluationWords.module"
    if swapped:
        source = module.read_text()
        def relocate(match):
            filename = "ReorderedApplication.module" if match[1] == "CallByValue.module" else match[1]
            return "import " + quoted(os.path.relpath(module.parent / filename, work))

        source = re.sub(r'import "([^"]+)"', relocate, source)
        module = work / "ReorderedLocalEvaluationWords.module"
        module.write_text(source)
    args = SimpleNamespace(cetta=binary, module=module, strategies=MODES, theory="calculus.Lambda", sort="Term")
    plans = capture(args, work)
    lean = ["import Mettapedia.GSLT.Compilation.EvaluationLocalWordSaturation",
            "import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader",
            "open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands",
            f"#module_tree {quoted(module)} as Input", CHECKER]
    rounds = cases = 0
    for mode, plan in zip(MODES, plans):
        lean.extend(["#eval show IO Unit from do",
                     f"  let some mode := SestoftAgreement.modes.find? (fun m => m.key == {quoted(mode)}) | throw (IO.userError \"unknown mode\")",
                     f"  let text ← IO.FS.readFile {quoted(plan)}",
                     '  match checked : Frames.verifyReading Input.library Input.document mode "calculus.Lambda" text with',
                     '  | .error _ => throw (IO.userError "unqualified export")',
                     '  | .ok image =>'])
        for label, (term, proof), fuel in examples(swapped):
            name = f"{mode}-{label}"
            seed = work / f"{name}.seed"
            trace = work / f"{name}.trace"
            outcome = work / f"{name}.outcome"
            program = work / f"{name}.tcalc"
            seed.write_text(f'(w-eval "{mode}" {term} halt {numeral(fuel)} nil)\n')
            program.write_text("(store set)\n(step every)\n" + seed.read_text() + plan.read_text())
            snapshots, (states, paid, finished) = capture_run(binary, program, 100000, "run")
            if not finished or paid != len(snapshots) or states != paid or paid < 2:
                raise ValueError(f"{name}: incomplete reference run or wrong run meter")
            trace.write_text("\n".join(snapshots) + "\n")
            final, meter = capture_run(binary, program, paid, "outcomes")
            if meter != (paid, paid, True) or len(final) != 1:
                raise ValueError(f"{name}: outcome missing at measured first terminal inspection")
            outcome.write_text(final[0] + "\n")
            early, meter = capture_run(binary, program, paid-1, "outcomes")
            if early or meter != (paid, paid-1, False):
                raise ValueError(f"{name}: wrong cutoff result {meter}")
            later, meter = capture_run(binary, program, paid+1, "outcomes")
            if later != final or meter != (paid, paid, True):
                raise ValueError(f"{name}: extending the terminal allowance changed its result")
            lean.append(f"    checkCase image.installed.rows {quoted(seed)} {quoted(trace)} {quoted(outcome)} {paid} "
                        f"(NativeWork.deliver checked {proof} {fuel}) "
                        + ("true" if cases == 0 else "false"))
            rounds += paid
            cases += 1
        lean.append(f"    IO.println {quoted(layout + '/' + mode + ': all five traces agree')}")
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=PACKAGE, input="\n".join(lean) + "\n", text=True)
    result.check_returncode()
    return cases, rounds


def check_layout_work(binary, exports):
    """Distinguish two field layouts at a common native work limit."""
    declared = exports / "declared/ByValue-growing.tcalc"
    reordered = exports / "reordered/ByValue-growing.tcalc"
    def inspections(path):
        with path.with_suffix(".trace").open() as states:
            return sum(1 for _ in states)
    limit = inspections(declared)
    later = inspections(reordered)
    left, first = capture_run(binary, declared, limit, "outcomes")
    right, short = capture_run(binary, reordered, limit, "outcomes")
    complete, last = capture_run(binary, reordered, later, "outcomes")
    if not (first == (limit, limit, True) and len(left) == 1 and "(w-pending " in left[0]
            and not right and short == (limit + 1, limit, False)
            and last == (later, later, True) and len(complete) == 1 and "(w-pending " in complete[0]):
        raise ValueError("the two qualified layouts did not exhibit the expected work-budget distinction")
    print(f"PASS: the same by-value beta cut is delivered at {limit} and {later} native inspections")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="gslt-word-delivery-") as temp:
        results = [check_layout(opts.cetta.resolve(), Path(temp), swapped) for swapped in (False, True)]
        check_layout_work(opts.cetta.resolve(), Path(temp))
    print(f"PASS: {sum(c for c, _ in results)} native executions; {sum(n for _, n in results)} complete snapshots; "
          "total evaluator, exact terminal and adjacent native limits")
