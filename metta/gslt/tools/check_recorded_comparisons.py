#!/usr/bin/env python3
"""Replay primitive evidence from native comparisons captured during Megalodon checking.

Run with a CeTTa executable and the captured question file. The native runner
and Lean verifier receive independently decoded copies of the input DAG.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import re
import subprocess
import tempfile

import check_comparison as compare

PACKAGE = compare.HERE.parents[1] / "lean/mettapedia"
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|[()]|[^\s()"]+')


def fields(form):
    """Immediate children of one native S-expression, retaining their exact wire spelling."""
    depth = 0
    start = None
    for token in TOKEN.finditer(form):
        value = token[0]
        if value == "(":
            if depth == 1:
                start = token.start()
            depth += 1
        elif value == ")":
            depth -= 1
            if depth == 1:
                yield form[start:token.end()]
            if depth < 0:
                raise ValueError("unbalanced native form")
        elif depth == 1:
            yield value
    if depth:
        raise ValueError("unfinished native form")


def name_atom(value):
    n = int(value)
    letters = ""
    while n:
        letters += "i" if n & 1 else "o"
        n >>= 1
    return json.dumps("d" + letters)


def index_atom(value):
    return json.dumps("p" * (int(value) + 1))


def compact(outcome):
    """The verdict, firing records and the actual read facts supporting the records."""
    outer = fields(outcome)
    if next(outer, None) != "outcome":
        raise ValueError("expected native outcome")
    rows = set(outer)
    evidence = {r for r in rows if r.startswith(("(comparison-fire ", "(verdict "))}
    for record in list(evidence):
        if not record.startswith("(comparison-fire "):
            continue
        _, _, _, _, _, ports = fields(record)
        while ports != "nil":
            tag, port, ports = fields(ports)
            if tag != "cell" or port not in rows:
                raise ValueError("record lacks its actual ground read")
            evidence.add(port)
    return "\n".join(sorted(evidence))


def run_case(args, annotated, item):
    label, question = item
    nodes, defs, left, right, expected = question
    term = compare.derived_terms(nodes, name_atom, index_atom)
    defined = {n for n, _, _, _ in defs}
    ranked = sorted(defs, key=lambda d: d[1])
    data = [f'(holds "defined" {rank} {compare.cells([f"(fv {name_atom(n)})", term(body)])})'
            for n, rank, _, body in ranked]
    # The kernel seed includes the undefined names in the query and all definition bodies.
    def references(i, seen, names):
        if i not in seen:
            seen.add(i)
            tag, *children = nodes[i]
            if tag == "N":
                names.add(int(children[0]))
            for child in children[:compare.KIDS.get(tag, 0)]:
                references(int(child), seen, names)
    seen, names = set(), set()
    for i in [left, right, *(b for _, _, _, b in defs)]:
        references(i, seen, names)
    data += [f'(entry (ap "Named" (cell (fv {name_atom(n)}) nil)) none)' for n in sorted(names - defined)]
    pair = f'"Tm" {term(left)} {term(right)}'
    suffix = "\n".join(["(budget 1000000)", "(halt (verdict yes))", "(halt (verdict no))",
                        *data, f"(question {pair})", f"(compare {pair})", ""])
    output, _ = compare.run(args, annotated + "\n" + suffix, ".tcalc", ["--lang", "tcalc"], check=True)
    records = [line for line in output.splitlines() if line.startswith("(outcome ")]
    if len(records) != 1 or "(finished true)" not in output:
        raise ValueError(f"{label}: no single finished outcome: {output[-400:]}")
    evidence = compact(records[0])
    yes = "(verdict yes)" in evidence.splitlines()
    no = "(verdict no)" in evidence.splitlines()
    if yes == no or expected not in ("?", "yes" if yes else "no"):
        raise ValueError(f"{label}: wrong native verdict")
    return dict(label=label, nodes=[dict(ident=i, kind=v[0], args=list(map(int, v[1:]))) for i, v in sorted(nodes.items())],
                defs=[dict(name=n, rank=i, ty=ty, body=b) for n, i, ty, b in ranked],
                left=left, right=right, yes=yes, suffix=suffix, evidence=evidence)


CHECK = r'''
import Mettapedia.Validation.Megalodon.RecordedComparison
import Mettapedia.Languages.Megalodon.ComparisonTextControls
open Lean (FromJson Json fromJson?)
open Mettapedia.Languages.Megalodon.ComparisonText
open Mettapedia.Validation.Megalodon
open Mettapedia.Languages.Megalodon.RuleModuleBindings (Name Tm Tp UNat)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.AuthoredTerms (Spelling)
open Mettapedia.Languages.Megalodon.AuthoredConversion (Places)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (readSource)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
private structure Vertex where
  ident : Nat
  kind : String
  args : List Nat
  deriving FromJson
private structure Definition where
  name : Nat
  rank : Nat
  ty : Nat
  body : Nat
  deriving FromJson
private structure Request where
  label : String
  nodes : List Vertex
  defs : List Definition
  left : Nat
  right : Nat
  yes : Bool
  suffix : String
  evidence : String
  deriving FromJson

private def nameOf : Nat → Name
  | 0 => .nil
  | n+1 => if (n+1)%2 = 1 then .i (nameOf ((n+1)/2)) else .o (nameOf ((n+1)/2))
termination_by n => n
private def spelling : Spelling where
  name n := "d" ++ Controls.spelling.name n
  index i := "p" ++ Controls.spelling.index i
  name_injective _ _ eq := Controls.spelling.name_injective ((String.append_right_inj _).mp eq)
  index_injective _ _ eq := Controls.spelling.index_injective ((String.append_right_inj _).mp eq)
private def places : Places := ⟨(2*·),fun n => 2*n+1,fun _ _ h => by dsimp at h; omega,fun _ _ h => by dsimp at h; omega⟩

private def inputs (q : Request) : Option (TermTrie × Tm × Tm) := do
  let mut types : Std.HashMap Nat Tp := {}
  let mut terms : Std.HashMap Nat Tm := {}
  for v in q.nodes do
    let mkTy := types.insert v.ident
    let mkTm := terms.insert v.ident
    match v.kind,v.args with
    | "o",[] => types := mkTy .prop
    | "v",[i] => types := mkTy (.var (UNat.ofNat i))
    | "b",[i] => types := mkTy (.base (UNat.ofNat i))
    | ">",[a,b] => types := mkTy (.arr (← types.get? a) (← types.get? b))
    | "P",[a] => types := mkTy (.all (← types.get? a))
    | "D",[i] => terms := mkTm (.db (UNat.ofNat i))
    | "N",[i] => terms := mkTm (.named (nameOf i))
    | "R",[i] => terms := mkTm (.prim (UNat.ofNat i))
    | "A",[f,a] => terms := mkTm (.app (← terms.get? f) (← terms.get? a))
    | "I",[p,r] => terms := mkTm (.imp (← terms.get? p) (← terms.get? r))
    | "L",[a,b] => terms := mkTm (.lam (← types.get? a) (← terms.get? b))
    | "F",[a,b] => terms := mkTm (.all (← types.get? a) (← terms.get? b))
    | "a",[f,t] => terms := mkTm (.typeApp (← terms.get? f) (← types.get? t))
    | "l",[b] => terms := mkTm (.typeLam (← terms.get? b))
    | "f",[b] => terms := mkTm (.typeAll (← terms.get? b))
    | _,_ => none
  let mut tt := TermTrie.nil
  for d in q.defs do
    tt := ttPutFn tt (nameOf d.name) (.defn (← types.get? d.ty) (← terms.get? d.body)) (UNat.ofNat d.rank)
  return (tt,← terms.get? q.left,← terms.get? q.right)

private def verify (program : String) (q : Request) : Except String (Nat × Nat) := do
  let some (tt,a,b) := inputs q | throw "ill-formed typed DAG"
  let suffix ← readSource q.suffix
  let some _ := Query.suffix (asked spelling tt places a b) suffix | throw "initial facts disagree with the kernel"
  let rows ← readSource q.evidence
  let report : Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds.Meter := ⟨0,0,some rows⟩
  unless Query.readout report == .answer q.yes do throw "invalid verdict"
  let certified := RecordedComparison.certify spelling tt places a b (program ++ "\n" ++ q.suffix) report
  let proposed := Mettapedia.Validation.Megalodon.RecordedComparison.explainOutcome spelling tt places a b report
  if q.yes then
    let some r := certified | throw "no checked article"
    let some original := proposed | throw "the corpus proposer missed its previously covered question"
    unless r.uses == original.uses do throw "the corpus proposal changed under source checking"
    return (r.edges.length,r.article.1.length)
  else
    unless certified.isNone && proposed.isNone do throw "article for a negative comparison"
    return (0,0)

private def batch (program data : String) (expected : Nat) : IO Unit := do
  let source ← IO.FS.readFile program
  let .ok code := readSource source | throw (IO.userError "bad program")
  unless code == Recording.prefixRows do throw (IO.userError "incorrect recorded program")
  let h ← IO.FS.Handle.mk data .read
  let mut accepted := 0
  let mut denied := 0
  let mut steps := 0
  let mut nodes := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let .ok q := (Json.parse line).bind (fromJson? (α := Request)) | throw (IO.userError "bad capture record")
    match verify source q with
    | .error msg => throw (IO.userError (q.label ++ ": " ++ msg))
    | .ok (m,n) =>
      if q.yes then accepted := accepted+1 else denied := denied+1
      steps := steps+m
      nodes := nodes+n
  unless accepted + denied = expected do throw (IO.userError s!"expected {expected} questions, read {accepted + denied}")
  IO.println s!"PASS: {accepted} positive native outcomes produced {nodes} Tier-0 nodes from {steps} primitive firings; {denied} negatives produced no article"
'''


def capture(args, path):
    annotated = compare.generated(args, record=True)
    jobs = []
    rng = random.Random(7)
    for doc, questions in compare.read(args.questions).items():
        jobs.extend((f"{doc} captured {i}", q) for i, q in enumerate(questions))
        if len(questions) > 1:
            jobs.extend((f"{doc} mixed {i}", compare.mix(*rng.sample(questions, 2))) for i in range(args.mixed))
    if not jobs:
        raise ValueError("capture input contains no comparison questions")
    (path / "program.tcalc").write_text(annotated)
    with (path / "captures.jsonl").open("w") as out, ThreadPoolExecutor(args.jobs) as pool:
        for case in pool.map(lambda i: run_case(args, annotated, i), jobs):
            out.write(json.dumps(case, separators=(",", ":")) + "\n")
    print(f"Recorded {len(jobs)} native questions.", flush=True)
    return len(jobs)


def verify_capture(path, count):
    program, captures = path / "program.tcalc", path / "captures.jsonl"
    code = CHECK + f"\n#eval batch {json.dumps(str(program))} {json.dumps(str(captures))} {count}\n"
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=PACKAGE, input=code, text=True, check=True)


def main(args):
    with tempfile.TemporaryDirectory(prefix="gslt-recorded-corpus-") as work:
        path = Path(work)
        verify_capture(path, capture(args, path))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=lambda p: Path(p).resolve())
    parser.add_argument("--questions", type=Path, default=compare.HERE / "tests/comparison/megalodon_questions.txt")
    parser.add_argument("--mixed", type=int, default=10)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--timeout", type=int, default=180)
    main(parser.parse_args())
