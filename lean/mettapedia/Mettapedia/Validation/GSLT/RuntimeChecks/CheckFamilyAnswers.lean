import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
import Mettapedia.Validation.GSLT.FamilyAnswers
import Mettapedia.Tools.Formats.GSLT.SourceFiles

/-! Replay complete search receipts at the common receiving stage.
The optional directory stores the native answers for subsequent audits. -/

set_option autoImplicit false

open Mettapedia.Validation.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open FamilyReading (Inquiry)
open Mettapedia.Tools.Formats.GSLT.SourceFiles (sourceFiles)

private def theory (root : System.FilePath) (r : ModuleGrammar.Reader) (name : String) :
    IO (FamilyReading.Document × Atom) := do
  let (input,raw) ← sourceFiles root (root / name)
  let (p,docs) ← IO.ofExcept (ContextualInputs.Guided.check r input raw)
  return ({input,parse := p},docs.main)

private def source (s : String) := (Lean.toJson s).compress

private def receipt (txt : String) : IO Atom := do
  let [.symbol "true",answer] ← IO.ofExcept (MovementReceipt.parse txt)
    | throw (IO.userError "expected one native answer")
  return answer

private def check (root : System.FilePath) (r : ModuleGrammar.Reader)
    (work : Option System.FilePath) (file family : String)
    (names : List String) (mutations : List (String × String)) : IO Unit := do
  let (doc,raw) ← theory root r file
  let qs ← IO.ofExcept (FamilyReading.read file family 0 raw)
  let mut files := [(file,doc)]
  for site in ← IO.ofExcept (FamilyReading.sources qs) do
    if (files.lookup site.file).isNone then
      let (other,_) ← theory root r site.file
      files := (site.file,other) :: files
  let lookup := fun k => files.lookup k
  for name in names do
    let some q := qs.find? (·.name == name) | throw (IO.userError s!"missing {name}")
    let command := "!(import! &self \"lib/tcalc_gslt_family.metta\")\n" ++
      s!"!(gslt:search-family {source file} {source family} {source name} LNil (rounds 0 0 24000))"
    let path := work.map (· / s!"{family}-{name}.txt")
    let raw ← CheckJudgmentSources.runCeTTa root #["--lang","petta","-e",command]
    if let some p := path then IO.FS.writeFile p raw
    let reply ← receipt raw
    let read := FamilyReading.Receiving.read r lookup q
    let result ← match read reply with
      | .error msg => throw (IO.userError s!"{family}.{name}: {msg}")
      | .ok ok => pure ok
    let mut tested := 0
    for (before,after) in mutations do
      let altered := raw.replace before after
      if altered != raw then
        let changed ← receipt altered
        if (read changed).isOk then throw (IO.userError s!"{family}.{name} accepted change {before}")
        tested := tested + 1
    unless tested > 0 do throw (IO.userError s!"no mutation exercised {family}.{name}")
    IO.println s!"{family}.{name} at {result.target.site.name}: {result.answers.map (·.lines.length)} lines, {tested} changes refused"

/-- Use the same declarations as the argument-map tests. This version
writes the diagram, action and requests in the module as well. -/
private def portFamilies := r##"
  Family ChangeArguments {
    a = stage("Mark");
    b = stage("View");
    id = interpret(sorts(),operators(),judgments());
    translate = interpret(sorts(),operators(),
      judgments(["mark","view",ports("\"Succ\"(port0)","\"Tag\"(\"Succ\"(port0))")]));
    source = diagram(stages(a),arrows(),cone(a,routes(word())));
    dest = diagram(stages(b),arrows(),cone(b,routes(word())));
    g = diagram(stages(a,b),arrows(arrow(a,to(b,translate))),cone(b,routes(word(0),word())));
    q = «judgment-at»(at(a,claim("mark",["Zero"(),"Tag"("Zero"())])));
    ask direct = fixed(g), q;
    ask moved = fixed(along(source,legs(via(to(b,translate))),dest)), q;
  }
  Family ChangeScope {
    a = stage("BinderSource");
    b = stage("BinderTarget");
    translate = interpret(sorts(),operators(),
      judgments(["hold","bind",ports("\"Box\"(^a.\"Fork\"(a,port0))")],
                ["inside","has",ports("port0","\"Box\"(^a.\"Fork\"(a,port0))")]));
    g = diagram(stages(a,b),arrows(arrow(a,to(b,translate))),cone(b,routes(word(0),word())));
    ask bound = fixed(g), «judgment-at»(at(a,claim("hold",["A"()])));
    ask local = fixed(g), «judgment-at»(at(a,claim("inside",["A"()])));
  }
  Family Copy {
    a = stage("Data");
    b = index(1,stage("Data"));
    translate = interpret(sorts(),operators(["Wrap","\"Fork\"(x,x)"]),judgments());
    g = diagram(stages(a,b),arrows(arrow(a,to(b,translate))),cone(b,routes(word(0),word())));
    ask copied = fixed(g), between(at(a,"T","Wrap"("A"())),at(b,"T","Fork"("A"(),"A"())));
  }
"##

private def ports (root : System.FilePath) (r : ModuleGrammar.Reader)
    (work : Option System.FilePath) (directory : System.FilePath) : IO Unit := do
  let original ← IO.FS.readFile (root / "tests/tcalc/argument_maps.module")
  let [declarations,tail] := original.splitOn "  theory Source()"
    | throw (IO.userError "cannot locate the default theory in the argument tests")
  let path := directory / "PortImages.module"
  IO.FS.writeFile path (declarations ++ portFamilies ++ "  theory Source()" ++ tail)
  let file := (← IO.FS.realPath path).toString
  let run := check root r work file
  run "ChangeArguments" ["direct","moved"] [("port0","port1"),("visit (stage","visit (stage-at 5")]
  run "ChangeScope" ["bound","local"] [("port0","port1"),("fresh 0 0","fresh 0 1"),
      ("(\"Fork\" ^0 (\"A\"))","(\"Fork\" ^0 ^0)")]
  run "Copy" ["copied"] [("x,x","x,y"),("probe-at 0","probe-at 1")]

def main (args : List String) : IO Unit := do
  let some base ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  let root ← IO.FS.realPath base
  let work := args.head?.map System.FilePath.mk
  if let some dir := work then IO.FS.createDirAll dir
  let run := check root r work
  run "examples/LinkedVisits.module" "Linked" ["ticket","stepHere"]
    [("parents 1","parents 2"),("rewrite \"Reduce\"","rewrite \"Other\"")]
  run "examples/IndexedVisits.module" "Pair" ["open"]
    [("hypothesis 0 0","hypothesis 1 0"),("parents 1","parents 2"),
      ("arguments @4","arguments @0"),("use 0","use 1")]
  run "examples/IndexedVisits.module" "Erase" ["path"] [("probe-at 0","probe-at 1")]
  run "examples/PermissionRows.module" "Permissions" ["before","alternative"]
    [("(fact \"Allowed\"","(fact \"Changed\""),("rewrite \"Pass\"","rewrite \"Wrong\"")]
  run "examples/TwoVisits.module" "Visits" ["after","reindexed"]
    [("at 0 0 0 0 1","at 0 0 0 0 0"),("parents 1","parents 2"),
     ("rewrite \"Open\"","rewrite \"Closed\""),("word 1 3","word 2 3"),
     ("via (to","via (to (stage \"bad\" \"C\") (interpret (sorts) (operators) (judgments))) (to"),
     ("relation-step \"mark\"","relation-step \"finish\"")]
  match work with
  | none => IO.FS.withTempDir (ports root r none)
  | some dir => ports root r work dir
