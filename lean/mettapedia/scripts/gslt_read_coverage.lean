import Mettapedia.Tools.Formats.GSLT.ClauseSources
import Mettapedia.GSLT.Compilation.Correctness.Presentations.IndexedApplications
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
import Mettapedia.GSLT.LanguageDef.ModuleSource.SuppliedNotation

/-! Emit one JSON observation for the default and every declared theory.
The source chart is shared. Check the installation of each grammar reading,
even when several carry identical tokens. -/

set_option autoImplicit false

open Mettapedia.Tools.Formats.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

private def report (path : String) (pick : Option String) (arity : Nat)
    (result : String) (detail := "") (readings := 0) (rules : List String := [])
    (obligations : List String := []) : IO Unit := do
  IO.println (Lean.Json.mkObj [("file", Lean.toJson path), ("selector", Lean.toJson pick),
    ("parameters", Lean.toJson arity), ("result", Lean.toJson result), ("detail", Lean.toJson detail),
    ("parses", Lean.toJson readings), ("rules", Lean.toJson rules),
    ("obligations", Lean.toJson obligations)]).compress
  (← IO.getStdout).flush

open IndCompiler.Contextual
open ModuleGrammar (Files Reader)

private def cached (r : Reader) (input : Files String) (p : Reader.Parse) (docs : Files Atom)
    (parsed : r.fileTrees input p = some docs) (pick : Option String) (env : Atom) :=
  Installation.submitParsed ⟨r,input,SourceInstallation.selection pick env⟩ p docs parsed
    SourceInstallation.proposal

private theorem cached_eq (r : Reader) (input : Files String) (p : Reader.Parse) (docs : Files Atom)
    (parsed : r.fileTrees input p = some docs) (pick : Option String) (env : Atom) :
    cached r input p docs parsed pick env = SourceInstallation.install r input pick p env :=
  (Installation.submit_eq ⟨r,input,SourceInstallation.selection pick env⟩ p docs parsed _).symm

open Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations
open InductiveSyntax (Term)

private def quoted (x : String) := (Lean.toJson x).compress

/-- An operation signature can be open in a family parameter. Compare
the whole telescope, including indices and their binders, before
classifying such a declaration as an interface. -/
private def operand (ctx : List String) (outer : Bool) :
    Term → List String → LbnfDecode.Decode String
  | .name x,args => do
    if ctx.contains x then
      if args.isEmpty then return x
      return "(@apply " ++ String.intercalate " " (x :: args) ++ ")"
    if outer && args.isEmpty then return quoted x
    return "(" ++ String.intercalate " " (quoted x :: args) ++ ")"
  | .app f x,args => do
    let a ← operand ctx false x []
    operand ctx outer f (a :: args)
  | .arrow a b,[] => return s!"(Arrow {← operand ctx false a []} {← operand ctx false b []})"
  | .pi x a b,[] => do
    if ctx.contains x then throw "an operation slot shadows an earlier index"
    return s!"(Pi {← operand ctx false a []} ({x}. {← operand (x :: ctx) false b []}))"
  | _,_ => throw "invalid open-interface application"
termination_by structural t _ => t

private def telescope (ctx : List String) (result : Term) :
    List Argument → LbnfDecode.Decode String
  | [] => return s!"(result {← operand ctx true result []})"
  | a :: rest => do
    let ty ← operand ctx true a.binder.type []
    return s!"(Pi {ty} ({a.name}. {← telescope (a.name :: ctx) result rest}))"

private def serialized (op : Operation) : LbnfDecode.Decode String := do
  return s!"(telescope {quoted op.name} {← telescope [] op.result op.arguments})"

private structure Reading where
  rules : List String := []
  obligations : List String := []
  deriving DecidableEq

private def observe (docs : Files Atom) (pick : Option String) :
    LbnfDecode.Decode Program → LbnfDecode.Decode Reading
  | .ok i => return {rules := i.source.sites.map (·.statement.name)}
  | .error msg => do
    let .ok src := MovementTelescopes.select docs.library docs.main pick | throw msg
    let some v := IndexedApplications.interface? src | throw msg
    return {obligations := ← v.rows.mapM serialized}

private def plans (guided : Bool) (forms : Option IndexedSource.Notation) (r : Reader) (input : Files String) (raw : Files Atom) :
    LbnfDecode.Decode (List (Option String → Atom → LbnfDecode.Decode Reading)) := do
  let annotated := fun p pick env =>
    (IndexedApplications.install r input pick p env (forms.getD {})).map (·.program)
  if guided then
    match result : ContextualInputs.Guided.check r input raw with
    | .error msg => throw msg
    | .ok (p,docs) =>
      let seen := (ContextualInputs.Guided.replayed r input raw result).1
      if forms.isSome then return [fun pick env => observe docs pick (annotated p pick env)]
      return [fun pick env => observe docs pick ((cached r input p docs seen pick env).map (·.program))]
  let batch ← ModuleTelescope.compare r input raw 32768
  if forms.isSome then return batch.map fun (p,docs) pick env => observe docs pick (annotated p pick env)
  return batch.map fun (p,docs) pick env =>
    observe docs pick ((SourceInstallation.install r input pick p env).map (·.program))

private def checkFile (guided : Bool) (forms : Option IndexedSource.Notation) (root : System.FilePath) (reader : ModuleGrammar.Reader)
    (roots : List System.FilePath) (env : Atom) (path : String) : IO Unit := do
  try
    let file ← IO.FS.realPath path
    let (page,tree) ← ClauseSources.read reader root file roots
    let theories ← IO.ofExcept (ContextualInputs.selectors tree)
    let choices := (none,0) :: theories.map fun (name,arity) => (some name,arity)
    let loaded : Except String _ ← try
      pure (.ok (← ClauseSources.resolveImports reader root file tree roots))
    catch e => pure (.error e.toString)
    if let .error reason := loaded then
      let localFile : Files String := ⟨[],page.text⟩
      let _ ← IO.ofExcept (ContextualInputs.Guided.check reader localFile ⟨[],tree⟩)
      for (pick,arity) in choices do report path pick arity "input" reason
      return
    let (input,raw) ← IO.ofExcept loaded
    let parses := plans guided forms reader {input with main := page.text} raw
    for (pick,arity) in choices do
      if let .error msg := page.accept pick then
        report path pick arity "refused" msg
        continue
      match parses with
      | .error msg => report path pick arity "parse" msg
      | .ok batch =>
        let trial := batch.mapM fun install => install pick env
        match trial with
        | .error msg => report path pick arity "refused" msg batch.length
        | .ok [] => report path pick arity "parse" "empty chart"
        | .ok (row::rest) =>
          if rest.all (· == row) then
            let status := if row.obligations.isEmpty then "installed" else "interface"
            report path pick arity status "" batch.length row.rules row.obligations
          else report path pick arity "disagreement" "declarations differ between readings" batch.length
  catch e => report path none 0 "input" e.toString

private def arguments (roots : List System.FilePath) (env : Atom) :
    List String → IO (List System.FilePath × Atom × List String)
  | "--library" :: folder :: xs => do
    arguments (roots ++ [← IO.FS.realPath folder]) env xs
  | "--relations" :: text :: xs => do
    let t ← IO.ofExcept (Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime.parseSExpr text)
    arguments roots (← IO.ofExcept (CheckJudgmentSources.importAtom t)) xs
  | [] => throw (IO.userError "usage: gsltReadCoverage [--guided] [--notation DEFINITIONS] [--library DIR] [--relations ENV] FILE ...")
  | files => return (roots, env, files)


private def baseExpression : Expr → Lean.Json
  | .ref x => .arr #[.str "ref",.str x]
  | .apply f args => .arr #[.str "apply", Lean.toJson f,.arr (args.map baseExpression).toArray]
  | .join a b => .arr #[.str "join",baseExpression a,baseExpression b]
  | .letIn x v b => .arr #[.str "let",.str x,baseExpression v,baseExpression b]
  | .extend none _ => .arr #[.str "extend",.null]
  | .extend (some p) _ => .arr #[.str "extend",baseExpression p]

/-- Retain the declarations and actual application expressions. A
synthetic context can be inserted immediately after the final theory,
without changing any existing body, attachment or module entry. -/
private def inventory (r : Reader) (input : String) (raw : Atom) :
    LbnfDecode.Decode Lean.Json := do
  let (_,docs) ← ContextualInputs.Guided.check r ⟨[],input⟩ ⟨[],raw⟩
  let moduleData ← ParametricAssembly.headers docs.main
  let rows ← ContextualInputs.theoryRows raw
  let stop ← match rows.getLast? with
    | none => pure (0,0)
    | some (.expression [_,_,_,.expression [_,_,endA,_,endB],_]) =>
      pure (← SourceOperands.natural endA,← SourceOperands.natural endB)
    | _ => throw "malformed declaration span"
  let theories := moduleData.theories.map fun t =>
    Lean.Json.mkObj [("name",.str t.name),("params",Lean.toJson (t.params.map fun p => (p.name,p.theory))),
      ("body",baseExpression t.body)]
  return Lean.Json.mkObj [("name",.str moduleData.name),("end",Lean.toJson stop),
    ("imports",Lean.toJson (moduleData.imports.map fun i => (i.qualifier,i.file))),
    ("theories",.arr theories.toArray),
    ("entry",(moduleData.entry.map fun (f,args) => baseExpression (.apply f args)).getD .null)]

/-- The application probes extend the original source. On a page with
custom notation the core grammar's byte positions belong to the expanded
text. Recover the original boundary by the complete trailing entry. -/
private def beforeEntry (source : String) : LbnfDecode.Decode (Nat × Nat) := do
  let page ← ClauseWords.page source
  let mut tail := ""
  for piece in (source.splitOn "}").reverse do
    tail := piece ++ tail
    if (ClauseWords.scan tail).toOption == some (page.entry ++ ["}"]) then
      return (source.length - tail.length,source.utf8ByteSize - tail.utf8ByteSize)
    tail := "}" ++ tail
  throw "cannot locate the final source declaration"

private def indexFiles (root : System.FilePath) (r : Reader) (paths : List String) : IO Unit := do
  for path in paths do
    let file ← IO.FS.realPath path
    let original ← IO.FS.readFile file
    let (page,raw) ← ClauseSources.read r root file
    let mut doc ← IO.ofExcept (inventory r page.text raw)
    if page.text != original then
      let coords ← IO.ofExcept (beforeEntry original)
      doc := doc.setObjVal! "end" (Lean.toJson coords)
    IO.println doc.compress
    (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let some reader := ContextualLexer.reader | throw (IO.userError "missing module grammar")
  if let "--declarations" :: files := args then
    return ← indexFiles (← IO.FS.realPath root) reader files
  let guided := args.head? == some "--guided"
  let rest := if guided then args.drop 1 else args
  let (forms,remaining) ← match rest with
    | "--notation" :: defs :: xs => pure (← IO.ofExcept (SourceFiles.readNotation defs),xs)
    | _ => pure (none,rest)
  let (roots,env,files) ← arguments [] (.symbol "relations") remaining
  for path in files do checkFile guided forms (← IO.FS.realPath root) reader roots env path
