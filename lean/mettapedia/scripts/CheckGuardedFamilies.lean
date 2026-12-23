import Mettapedia.Validation.GSLT.TypedPaths
import Mettapedia.Validation.GSLT.SelectedFamilies
import Mettapedia.Validation.GSLT.BinderArguments
import Mettapedia.Tools.Formats.GSLT.ModuleTree
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricEquality

/-!
Run with CETTA_ROOT set to a CeTTa checkout. The tests read the
authored family and replay its positive and negative certificates.
Set GUARDED_ONLY to a single file name to run that example alone.
-/

open Mettapedia.Validation.GSLT.GuardedFamilies

private def requireResults (file : String) : Option (List (String × Bool)) → IO Unit
  | none => throw <| IO.userError s!"{file} could not form every tested instance"
  | some results => do
    let failures := (results.filter (fun p => !p.2)).map Prod.fst
    if !failures.isEmpty then
      throw <| IO.userError s!"{file} failed {String.intercalate ", " failures}"
    IO.println s!"{file} passed {results.length} checks"


open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource

private def parsed (root path : System.FilePath) : IO ParametricDecode.Context := do
  let tree ← CheckJudgmentSources.readTree root path
  let some ctx := ModuleGrammar.Polymorphic.declarations (fun _ => true) ⟨[],tree⟩
    | throw <| IO.userError s!"could not read {path.fileName.getD "input"}"
  let d := ctx.signature
  for i in List.finRange d.rules.length do
    let r := (d.rules.get i).body
    let p ← IO.ofExcept (SortInference.constraints d r)
    let ts ← IO.ofExcept (ParametricSource.choices p)
    let _ ← IO.ofExcept (FamilyFormation.validate d i ts)
    if (SortEnumeration.sites ctx.families d i 0).isEmpty then
      throw <| IO.userError s!"{r.label} has no checked instance"
  return ctx

private def compareReaders (root path : System.FilePath)
    (test : ParametricDecode.Context → Option (List (String × Bool))) : IO Unit := do
  let label := path.fileName.getD "input"
  let expected ← parsed root path
  requireResults label (test expected)
  let some candidates := readings (← IO.FS.readFile path)
    | throw <| IO.userError s!"{label} parser did not finish"
  if candidates.isEmpty then throw <| IO.userError s!"{label} has no declared reading"
  for c in candidates, i in [0:candidates.length] do
    unless expected = c do
      throw <| IO.userError s!"{label} differs between the two declaration readers"
    requireResults s!"{label} packed reading {i+1}" (test c)

private def comparePaths (root path : System.FilePath) : IO Unit := do
  let label := path.fileName.getD "input"
  let tree ← CheckJudgmentSources.readTree root path
  let expected ← IO.ofExcept (Mettapedia.Validation.GSLT.TypedPaths.select tree "TypedPaths")
  let check := Mettapedia.Validation.GSLT.TypedPaths.controls
  requireResults label (check expected)
  let some reader := ModuleGrammar.Notation.moduleReader | throw <| IO.userError "missing module grammar"
  let read := ModuleGrammar.PathSources.read (fun _ => true) (some (["TypedPaths"],[]))
  let some candidates := reader.packed ⟨[],← IO.FS.readFile path⟩ 8192 read
    | throw <| IO.userError s!"{label} parser did not finish"
  if candidates.isEmpty then throw <| IO.userError s!"{label} did not select TypedPaths"
  for ((_,c),i) in candidates.zipIdx do
    unless c = expected do throw <| IO.userError s!"the readers disagree on {label}"
    requireResults s!"{label} packed reading {i+1}" (check c)

private def compareOrdinary (root path : System.FilePath) : IO Unit := do
  let label := path.fileName.getD "input"
  let tree ← CheckJudgmentSources.readTree root path
  let some expected := ModuleGrammar.Reader.ordinary .nominal ⟨[],tree⟩
    | throw <| IO.userError s!"could not select {label}"
  let check := Mettapedia.Validation.GSLT.Selected.check
  requireResults label (some (← IO.ofExcept (check expected)))
  let some reader := ModuleGrammar.Notation.moduleReader | throw <| IO.userError "missing module grammar"
  let some candidates := reader.packed ⟨[],← IO.FS.readFile path⟩ 4096 (ModuleGrammar.Reader.ordinary .nominal)
    | throw <| IO.userError s!"{label} parser did not finish"
  if candidates.isEmpty then throw <| IO.userError s!"{label} has no declared reading"
  for (_,e) in candidates, i in [0:candidates.length] do
    unless expected.language = e.language ∧ expected.labelled = e.labelled do
      throw <| IO.userError s!"{label} differs between the two declaration readers"
    requireResults s!"{label} packed reading {i+1}" (some (← IO.ofExcept (check e)))

private def binderControls (root : System.FilePath) : IO Unit := do
  let tests := root / "tests" / "tcalc"
  let modules := tests / "modules" / "gslt"
  let checks := [
    (modules / "refused_declared_binding.module",fun e => Mettapedia.Validation.GSLT.BinderArguments.law e true),
    (modules / "refused_rewrite_binder_scope.module",Mettapedia.Validation.GSLT.BinderArguments.wrongScope),
    (modules / "refused_rewrite_binder_sort.module",Mettapedia.Validation.GSLT.BinderArguments.wrongScope),
    (modules / "ExchangeBesideRest.module",fun e => Mettapedia.Validation.GSLT.BinderArguments.law e false),
    (tests / "scoped_guards.module",Mettapedia.Validation.GSLT.BinderArguments.repeated)]
  for (file,test) in checks do
    let tree ← CheckJudgmentSources.readTree root file
    let label := file.fileName.getD "input"
    let some e := ModuleGrammar.Reader.ordinary .nominal ⟨[],tree⟩
      | throw <| IO.userError s!"could not select {label}"
    match test e with
    | .error msg => throw <| IO.userError s!"{label} {msg}"
    | .ok true => IO.println s!"{label} retained the expected binder arguments or refusal"
    | .ok false => throw <| IO.userError s!"unexpected binder arguments in {label}"

#eval show IO Unit from do
  let some root ← IO.getEnv "CETTA_ROOT" | throw <| IO.userError "set CETTA_ROOT to a CeTTa checkout"
  let examples := System.FilePath.mk "../../metta/gslt/examples"
  let tests := System.FilePath.mk root / "tests" / "tcalc"
  let checks := [
    ("binders",binderControls root),
    ("guarded_images.module",comparePaths root (tests / "guarded_images.module")),
    ("freshness_premises.module",compareOrdinary root (tests / "freshness_premises.module")),
    ("GuardedContext.module",compareReaders root (examples / "GuardedContext.module") freshnessCases),
    ("ContextualLaws.module",compareReaders root (examples / "ContextualLaws.module") contextual),
    ("BilateralScopes.module",compareReaders root (examples / "BilateralScopes.module") bilateral),
    ("sort_scope.module",compareReaders root (tests / "sort_scope.module") sortedCalls)]
  let only ← IO.getEnv "GUARDED_ONLY"
  let selected := checks.filter (fun p => only.all (· == p.1))
  if selected.isEmpty then throw <| IO.userError "GUARDED_ONLY did not select a file"
  for (_,action) in selected do action
