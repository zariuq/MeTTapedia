#!/usr/bin/env python3
"""Check the complete emitted local strategy program, including beta and scope rules.

Build Mettapedia.GSLT.Compilation.EvaluationLocalWordFrames before running.
The generated files are inspected without reordering or deduplicating rows.
"""
import argparse
import json
import re
from pathlib import Path
import subprocess
import tempfile


def quoted(x):
    return json.dumps(str(x), ensure_ascii=False)


def capture(args, work):
    cetta = args.cetta.resolve()
    module = args.module.resolve()
    library = cetta.parent / "lib/tcalc_gslt_local_words.metta"
    script = [f'!(import! &self {quoted(library)})']
    files = []
    for i, key in enumerate(args.strategies):
        output = work / f"word-plan-{i}.tcalc"
        script.append(f'!(case (tcalc:word-generate {quoted(module)} {quoted(args.theory)} LNil '
                      f'(strategy {quoted(key)}) {quoted(args.sort)}) '
                      f'(((tcalc:word-generated $lang $key $sort $code) (fs:write {quoted(output)} $code)) '
                      '($why $why)))')
        files.append(output)
    job = work / "capture.metta"
    job.write_text("\n".join(script) + "\n")
    proc = subprocess.run([cetta, job], cwd=cetta.parent, stdout=subprocess.PIPE, text=True, check=True)
    for f, key in zip(files, args.strategies):
        if not f.is_file() or not f.stat().st_size:
            raise ValueError(f"{key}: generator did not export its program: {proc.stdout}")
    return files


def mutations(text):
    lines = text.splitlines()
    root = next(i for i, line in enumerate(lines) if line.startswith("(rule words.try "))
    plan = next(i for i, line in enumerate(lines) if line.startswith("(w-plan "))
    yield "lost plan", "\n".join(lines[:plan] + lines[plan + 1:])
    yield "duplicate plan", text + "\n" + lines[plan]
    yield "duplicate root", text + "\n" + lines[root]
    lhs, rhs = lines[root].split("(make (w-test ")
    subject, rest = rhs.split(" ", 1)
    first, second = lhs.split("(cell ", 1)[1].split(" (cell ", 1)
    second = second.split(" ", 1)[0]
    if subject not in (first, second):
        raise ValueError("the root rule has no recognizable function slot")
    wrong = second if subject == first else first
    yield "wrong operand", text.replace(lines[root], lhs + "(make (w-test " + wrong + " " + rest)
    yield "reversed root guard", text.replace(lines[root], lines[root].replace('"when"', '"unless"'))

    pop = next(line for line in lines if line.startswith("(rule words.pop.") and "(lam none " in line)
    stem, output = pop.split("(make ")
    joined = pop.replace(") (make ", " (w-ret $otherValue $otherStack $otherFuel $otherHistory)) (make ", 1)
    if joined == pop:
        raise ValueError("the return rule has no read/make boundary")
    yield "joined two live returns", text.replace(pop, joined)
    yield "lost binder", text.replace(pop, stem + "(make " + re.sub(r"\(lam none (\$v[0-9]+)\)", r"\1", output, count=1))
    push = next(line for line in lines if line.startswith("(rule words.push."))
    yield "missing push", text.replace(push, "")
    guarded = next(line for line in lines if line.startswith("(rule words.guard."))
    yield "duplicated guard", text + "\n" + guarded
    visit = next(line for line in lines if line.startswith("(rule words.pop.") and "hole" in line)
    yield "lost frame hole", text.replace(visit, visit.replace("hole", "nil", 1))

    outlet = next(line for line in lines if line.startswith("(rule w-guest.0.out "))
    for label, index in [("constant zero beta answer", "z"), ("list in beta answer index", "nil")]:
        changed, substitutions = re.subn(r" \$v[0-9]+\)\)\)$", f" (bv {index}))))", outlet)
        if substitutions != 1:
            raise ValueError("the beta outlet has no final result register")
        yield label, text.replace(outlet, changed)
    yield "lost beta answer", text.replace(outlet, "")
    yield "extra beta answer", text + "\n" + outlet.replace("w-guest.0.out", "w-guest.other.out", 1)
    lift = next(line for line in lines if line.startswith("(rule instantiate.16/1.ask "))
    wrong = lift.replace("(demand lift (, z ", "(demand lift (, (s z) ")
    if wrong == lift:
        raise ValueError("the scope library did not request lifting from zero")
    yield "wrong capture depth", text.replace(lift, wrong)
    yield "empty list at a numeric port", text.replace(lift, lift.replace("(demand lift (, z ", "(demand lift (, nil "))
    entry = next(line for line in lines if line.startswith("(rule instantiate.16.in "))
    wrong = re.sub(r"(\(instantiate\.16/0 \$v[0-9]+ )\$v[0-9]+", r"\1$v0", entry)
    if wrong == entry:
        raise ValueError("the substitution stage has no independent argument register")
    yield "aliased scope registers", text.replace(entry, wrong)

    end = next(line for line in lines if line.startswith("(rule words.halt "))
    yield "lost publication", text.replace(end, "")
    yield "injected answer", text + '\n(w-done (fv "extra") nil)'
    commit = next(line for line in lines if line.startswith("(rule words.contract "))
    new = commit.replace("(cell $t $w)", "(cell $u $w)")
    if new == commit:
        raise ValueError("the commit rule has no recognizable history")
    yield "recorded reduct in place of redex", text.replace(commit, new)
    query = next(line for line in lines if line.startswith("(rule words.ask "))
    wrong = query.replace("(make (demand w-guest $t))", "(make (answer w-guest $t $t))")
    if wrong == query:
        raise ValueError("the controller did not issue a guest demand")
    yield "controller supplies a beta answer", text.replace(query, wrong)
    yield "extra controller rule", text + "\n" + query.replace("words.ask", "words.other", 1)
    yield "duplicate initialization", text + '\n(store set)'


def check(args, work):
    files = capture(args, work)
    source = ["import Mettapedia.GSLT.Compilation.EvaluationLocalWordTypedTransfers",
              "import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader",
              "open Mettapedia.GSLT",
              "open scoped LanguageDef.ModuleSource.Commands",
              f"#module_tree {quoted(args.module.resolve())} as Input"]
    cases = [(key, path, True, key) for key, path in zip(args.strategies, files)]
    for i, (name, data) in enumerate(mutations(files[0].read_text())):
        bad = work / f"mutated-{i}.tcalc"
        bad.write_text(data)
        cases.append((args.strategies[0], bad, False, name))
    renamed = work / "renamed-registers.tcalc"
    renamed.write_text(re.sub(r"\$v([0-9]+)\b", r"$portRegister\1", files[0].read_text()))
    cases.append((args.strategies[0], renamed, True, "renamed registers"))
    verifier = "verifyReadingCounts" if args.sestoft else "verify"
    for key, path, positive, label in cases:
        source.extend(["#eval show IO Unit from do",
                       f"  let text ← IO.FS.readFile {quoted(path)}",
                       f"  let result := Compilation.EvaluationLocalWords.Frames.{verifier} Input.library Input.document "
                       f"{quoted(key)} {quoted(args.theory)} text",
                       "  match result with",
                       ("  | .ok n => " if positive else "  | .ok _ => ") + (f'IO.println ({quoted(label)} ++ ": " ++ toString n.1 ++ " plans, " ++ toString n.2 ++ " field rules")'
                                          if positive else f'throw (IO.userError {quoted(label + " was accepted")})'),
                       ("  | .error msg => " if positive else "  | .error _ => ") + (f'throw (IO.userError ({quoted(label + ": ")} ++ msg))'
                                             if positive else f'IO.println {quoted(label + " rejected")}')])
    if args.sestoft:
        # The semantic decoder maps the numeral zero and the empty list to the
        # same symbol. The full wire-schema checker above also enforces their sorts.
        for key, path, valid, label in cases:
            if valid or label in {"constant zero beta answer", "list in beta answer index"}:
                expected_flow = "false" if label == "list in beta answer index" else "true"
                source.extend(["#eval show IO Unit from do",
                               f"  let original ← IO.FS.readFile {quoted(files[0])}",
                               f"  let probe ← IO.FS.readFile {quoted(path)}",
                               "  let some originalMode := Compilation.EvaluationLocalWords.SestoftAgreement.modes.find? "
                               f"(fun m => m.key == {quoted(args.strategies[0])}) | throw (IO.userError \"unknown lambda strategy\")",
                               "  let .ok image := Compilation.EvaluationLocalWords.Frames.verifyReading Input.library Input.document "
                               f"originalMode {quoted(args.theory)} original | throw (IO.userError \"original failed\")",
                               "  let .ok rows := Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource probe "
                               "| throw (IO.userError \"register probe did not parse\")",
                               "  let names := Compilation.EvaluationLocalWords.SestoftAgreement.names image.functionLast",
                               "  let helpers := rows.filter Compilation.EvaluationLocalWords.Guest.Readback.helper",
                               f"  unless helpers.all (Compilation.EvaluationLocalWords.WireTypes.checkRule names) == {expected_flow} do",
                               f"    throw (IO.userError {quoted(label + ': unexpected register types')})",
                               f"  IO.println {quoted(label + ': register types ' + expected_flow)}"])
            if label == "joined two live returns":
                source.extend(["#eval show IO Unit from do",
                               f"  let changed ← IO.FS.readFile {quoted(path)}",
                               "  let .ok rows := Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource changed "
                               "| throw (IO.userError \"changed program did not parse\")",
                               "  if Compilation.EvaluationLocalWords.Publication.checkPredecessors rows then",
                               '    throw (IO.userError "admitted two control predecessors")',
                               '  IO.println "two-return join rejected by predecessor check"'])
                continue
            if label not in {"wrong capture depth", "empty list at a numeric port", "aliased scope registers",
                             "controller supplies a beta answer"}:
                continue
            expected = "true" if label in {"empty list at a numeric port", "controller supplies a beta answer"} else "false"
            source.extend(["#eval show IO Unit from do",
                           f"  let original ← IO.FS.readFile {quoted(files[0])}",
                           f"  let changed ← IO.FS.readFile {quoted(path)}",
                           "  let some m := Compilation.EvaluationLocalWords.SestoftAgreement.modes.find? "
                           f"(fun m => m.key == {quoted(key)}) | throw (IO.userError \"unknown lambda strategy\")",
                           "  let .ok image := Compilation.EvaluationLocalWords.Frames.verifyReading Input.library Input.document "
                           f"m {quoted(args.theory)} original | throw (IO.userError \"original failed\")",
                           "  let .ok rows := Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource changed "
                           "| throw (IO.userError \"changed program did not parse\")",
                           "  let names := Compilation.EvaluationLocalWords.SestoftAgreement.names image.functionLast",
                           f"  unless Compilation.EvaluationLocalWords.Guest.Readback.check names rows == {expected} do",
                           f"    throw (IO.userError {quoted(label + ': unexpected register readback')})",
                           f"  IO.println {quoted(label + ': independent helper readback ' + expected)}"])
            if label == "controller supplies a beta answer":
                source.extend(["  if Compilation.EvaluationLocalWords.Frames.checkWriters names rows then",
                               '    throw (IO.userError "admitted a controller-supplied beta answer")',
                               '  IO.println "controller-supplied answer rejected by writer check"'])
    package = Path(__file__).resolve().parents[3] / "lean/mettapedia"
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=package, input="\n".join(source) + "\n",
                   text=True, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sestoft", action="store_true",
                        help="also check the independent lambda reading of the same compiled program")
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("theory")
    parser.add_argument("sort")
    parser.add_argument("strategies", nargs="+")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(args, Path(work))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as err:
        raise SystemExit(str(err)) from None
