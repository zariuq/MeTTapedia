import Mettapedia.Validation.GSLT.DeclaredSteps
import Mettapedia.Validation.GSLT.ApplicationRoles
import Mettapedia.Validation.GSLT.CollectionAlternatives
import Mettapedia.Validation.GSLT.ScopedInstantiations
import Mettapedia.Tools.Formats.GSLT.ModuleTree
import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees

/-!
Run from the Lean package with CETTA_ROOT set to the CeTTa checkout.
Read each example through both source readers and check its actual
proof in the resulting declaration context. AUTHORED_ONLY can select
one module file name.
-/

open Mettapedia.Validation.GSLT.AuthoredSteps
open Mettapedia.Validation.GSLT
open Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CheckJudgmentSources (readTree)

private structure Example where
  file : System.FilePath
  imports : List (String × System.FilePath)
  cases : Entry → Except String Examples

private def parsed (root : System.FilePath) (exampleFile : Example) : IO Entry := do
  let library ← exampleFile.imports.mapM fun (label,path) => do
    return (label,← readTree root path)
  let trees : Files Atom := ⟨library,← readTree root exampleFile.file⟩
  let some e := Reader.ordinary .nominal trees | throw <| IO.userError "theory application failed"
  return e

private def checkCases (file : String) (examples : Examples) (accept : Sample → Bool) : IO Unit := do
  let failures := examples.filterMap fun (label,test,expected) =>
    if accept test == expected then none else some label
  unless failures.isEmpty do
    throw <| IO.userError s!"{file} failed {String.intercalate ", " failures}"

private def both (reader : Reader) (item : Example) (e : Entry) (cases : Examples) : IO Unit := do
  let file := item.file.fileName.getD "input"
  let imports ← item.imports.mapM fun (name,path) => do
    return (name,← IO.FS.readFile path)
  let text : Files String := ⟨imports,← IO.FS.readFile item.file⟩
  let some done := reader.entries 8192 text .nominal
    | throw <| IO.userError s!"{file} parser did not finish"
  if done.isEmpty then throw <| IO.userError s!"{file} has no selected theory"
  for (p,entry) in done do
    unless entry.language == e.language && entry.labelled == e.labelled do
      throw <| IO.userError s!"{file} changed an authored binder or collection"
    checkCases file cases (fun s => s.accept reader text p)
    if file == "ImportingRho.module" then
      let direct ← IO.ofExcept (DeclaredSteps.carriers e)
      let packed ← IO.ofExcept (DeclaredSteps.carriers entry)
      unless direct == packed do throw <| IO.userError "the collection choices differ"
      IO.println s!"{file} checked {packed.1} inferred and {packed.2} open carrier profiles per reading"
  IO.println s!"{file} passed {cases.length} checks per reading, {done.length} packed readings"

private structure FamilyCheck where
  file : System.FilePath
  imports : List String
  inspect : Entry → Except String Nat

private def formed (test : Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family →
    Except String Nat) (e : Entry) : Except String Nat := do
  test (← Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.read e [])

private def checkFamilies (root : System.FilePath) (reader : Reader) (item : FamilyCheck) :
    IO Unit := do
  let file := item.file.fileName.getD "input"
  let imported : List (String × Atom × String) ← item.imports.mapM fun (name : String) => do
    let path := System.FilePath.mk "artifacts/oslf-languages" / name
    return (name,← readTree root path,← IO.FS.readFile path)
  let ast : Files Atom := ⟨imported.map (fun x => (x.1,x.2.1)),← readTree root item.file⟩
  let src : Files String := ⟨imported.map (fun x => (x.1,x.2.2)),← IO.FS.readFile item.file⟩
  let some e := Reader.ordinary .nominal ast
    | throw <| IO.userError s!"{file} has no selected theory"
  let count ← IO.ofExcept (item.inspect e)
  let some readings := reader.entries 8192 src .nominal
    | throw <| IO.userError s!"incomplete chart for {file}"
  if readings.isEmpty then throw <| IO.userError s!"no chart reading of {file}"
  for (_,p) in readings do
    unless p.labelled == e.labelled && (← IO.ofExcept (item.inspect p)) == count do
      throw <| IO.userError s!"typed visits differ between the file readers for {file}"
  IO.println s!"{file} checked {count} visits or declaration decisions per reading, {readings.length} packed readings"

#eval show IO Unit from do
  let some root ← IO.getEnv "CETTA_ROOT" | throw <| IO.userError "set CETTA_ROOT to a CeTTa checkout"
  let tests := System.FilePath.mk root / "tests" / "tcalc" / "modules" / "gslt"
  let lib := System.FilePath.mk "../../metta/gslt"
  let examples : List Example := [
    ⟨System.FilePath.mk root / "tests" / "tcalc" / "application_roles.module",[],ApplicationRoles.read "$eval"⟩,
    ⟨lib / "examples" / "ContextualArguments.module",[],fun _ => .ok applications⟩,
    ⟨System.FilePath.mk root / "tests" / "tcalc" / "freshness_premises.module",[],inPlace⟩,
    ⟨tests / "Exporting.module",[],fun _ => .ok exported⟩,
    ⟨lib / "module" / "NamedReplacementControl.module",[],fun _ => .ok replaced⟩,
    ⟨tests / "ImportingRho.module",[("Rho.module","artifacts/oslf-languages/Rho.module")],imported⟩]
  let only ← IO.getEnv "AUTHORED_ONLY"
  let selected := examples.filter (fun t => only.isNone || only == t.file.fileName)
  let calls := System.FilePath.mk root / "tests" / "tcalc" / "scoped_guards.module"
  let includeCalls := only.isNone || only == calls.fileName
  let fixtures := System.FilePath.mk root / "tests" / "tcalc"
  let families : List FamilyCheck := [
    ⟨fixtures / "collection_alternatives.module",[],CollectionAlternatives.inspect⟩,
    ⟨fixtures / "carrier_growth.module",["PiParallel.module","Pi.module"],formed ScopedInstantiations.carriers⟩,
    ⟨fixtures / "local_premises.module",[],formed ScopedInstantiations.weaken⟩,
    ⟨fixtures / "quantified_premises.module",[],formed ScopedInstantiations.members⟩,
    ⟨fixtures / "modules" / "logic" / "RelationalLogic.module",[],formed ScopedInstantiations.caller⟩,
    ⟨tests / "refused_declared_binding.module",[],formed ScopedInstantiations.shadowed⟩]
  let typed := families.filter (fun t => only.isNone || only == t.file.fileName)
  if selected.isEmpty && !includeCalls && typed.isEmpty then
    throw <| IO.userError "AUTHORED_ONLY did not select a file"
  let checked ← selected.mapM fun item => do
    let e ← parsed root item
    let s ← IO.ofExcept (proposal e)
    let _ ← IO.ofExcept s.issue
    let cases ← IO.ofExcept (item.cases e)
    checkCases (item.file.fileName.getD "input") cases (check e)
    return (item,e,cases)
  let some reader := Notation.moduleReader | throw <| IO.userError "missing module grammar"
  for (item,e,cases) in checked do both reader item e cases
  if includeCalls then
    let tree ← readTree root calls
    let some direct := Reader.ordinary .nominal ⟨[],tree⟩
      | throw <| IO.userError "the relation calls have no selected theory"
    let count ← IO.ofExcept (DeclaredSteps.compare direct ⟨[],← IO.FS.readFile calls⟩ 8192)
    IO.println s!"scoped_guards.module checked both directions of ReadBody across {count} packed readings"
  for item in typed do checkFamilies root reader item
