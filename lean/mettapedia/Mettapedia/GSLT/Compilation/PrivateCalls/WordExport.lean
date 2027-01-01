module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Compile
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
meta import Mettapedia.GSLT.Compilation.PrivateCalls.Compile
meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

@[expose] public section

/-! Export an authored evaluation strategy for the native private-call observer. -/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Export

open Lean Elab Command
open Mettapedia.OSLF.MeTTaIL Syntax

structure Selection where
  library : ModuleProgram.Library
  document : LanguageDef.ModuleSource.Document
  theory : String
  presentation : LanguageDef.Source

public meta section

namespace InterpreterPolicy
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../../../metta/gslt/lib/InterpreterStrategies.module"

end InterpreterPolicy

def authoredJson (artifact : PrivateCalls.Compile.Artifact) (theory mode : String) : Json :=
  (toJson artifact).setObjVal! "selection" (Json.mkObj [("theory", .str theory), ("strategy", .str mode)])

unsafe def readSelection (input : Name) (target : String) : CommandElabM Selection := do
  let documentId ← liftCoreM (realizeGlobalConstNoOverload (mkIdent (input ++ `document)))
  let libraryId ← liftCoreM (realizeGlobalConstNoOverload (mkIdent (input ++ `library)))
  let document ← liftTermElabM (Meta.evalExpr LanguageDef.ModuleSource.Document
    (mkConst ``LanguageDef.ModuleSource.Document) (mkConst documentId))
  let library ← liftTermElabM (Meta.evalExpr ModuleProgram.Library
    (mkConst ``ModuleProgram.Library) (mkConst libraryId))
  let requested := if target.isEmpty then none else some target
  let (theory, presentation) ← ofExcept (EvaluationLocalWords.readLocal library document requested)
  return ⟨library,document,theory,presentation⟩

def loadSelection (file : String) (roots : List String) : CommandElabM Name := do
  let here := (System.FilePath.mk (← getFileName)).parent.getD "."
  LanguageDef.ModuleSource.Loader.loadTree (here / file) (roots.map (here / ·))

def writeArtifact (artifact : PrivateCalls.Compile.Artifact) (theory mode dest : String) : CommandElabM Unit := do
  let here := System.FilePath.mk (← getFileName)
  IO.FS.writeFile (here.parent.getD "." / dest) ((authoredJson artifact theory mode).compress ++ "\n")

def writePaper (paper : String) (dest : String) : CommandElabM Unit := do
  let here := System.FilePath.mk (← getFileName)
  IO.FS.writeFile (here.parent.getD "." / dest) paper

protected unsafe def exportStrategy (input : Name) (target mode dest : String)
    (heads : Bool := false) : CommandElabM Unit := do
  let selected ← readSelection input target
  let program ← ofExcept (EvaluationLocalWords.compileAt selected.document selected.theory selected.presentation mode)
  let artifact ← ofExcept (if heads then PrivateCalls.Compile.compileHeads program mode
    else PrivateCalls.Compile.compileObserved program mode)
  writeArtifact artifact selected.theory mode dest

/-- Use the alias declared by `#module_tree`. An empty theory selects the module's entry. -/
syntax (name := exportPrivateEvaluation) "#export_private_evaluation " ident str str str : command

@[command_elab exportPrivateEvaluation]
unsafe def elabExportPrivateEvaluation : CommandElab := fun stx => do
  let `(command| #export_private_evaluation $input:ident $target:str $mode:str $dest:str) := stx
    | throwUnsupportedSyntax
  Mettapedia.GSLT.Compilation.PrivateCalls.Export.exportStrategy
    input.getId target.getString mode.getString dest.getString

syntax (name := exportPrivateEvaluationFrom) "#export_private_evaluation_from " str str str str
  (" using " "[" str,* "]")? (" observing " str)? : command

@[command_elab exportPrivateEvaluationFrom]
unsafe def elabExportPrivateEvaluationFrom : CommandElab := fun stx => do
  let `(command| #export_private_evaluation_from $file:str $target:str $mode:str $dest:str
    $[using [$roots:str,*]]? $[observing $observation:str]?) := stx
    | throwUnsupportedSyntax
  let roots := roots.toList.flatMap fun paths => paths.getElems.toList.map (·.getString)
  let input ← loadSelection file.getString roots
  if let some query := observation then
    unless query.getString == "heads" do throwErrorAt query "expected observing \"heads\""
  Mettapedia.GSLT.Compilation.PrivateCalls.Export.exportStrategy
    input target.getString mode.getString dest.getString observation.isSome

/-- The empty strategy name uses the selected theory's default evaluation. -/
syntax (name := exportTransformStrategy) "#export_transform_strategy " str str str str
  (" using " "[" str,* "]")? : command

@[command_elab exportTransformStrategy]
unsafe def elabExportTransformStrategy : CommandElab := fun stx => do
  let `(command| #export_transform_strategy $file:str $target:str $mode:str $dest:str
    $[using [$roots:str,*]]?) := stx
    | throwUnsupportedSyntax
  let roots := roots.toList.flatMap fun paths => paths.getElems.toList.map (·.getString)
  let selected ← withoutModifyingEnv do
    let input ← loadSelection file.getString roots
    readSelection input target.getString
  let requested := if mode.getString.isEmpty then none else some mode.getString
  let fallback ← ofExcept ((LanguageDef.ModuleSource.selectStrategy
    InterpreterPolicy.InterpreterStrategies.strategies "Default" "MeTTa").mapError reprStr)
  let (strategies, key) ← ofExcept (EvaluationLocalWords.resolveForInterpreter
    selected.document selected.theory selected.presentation fallback requested)
  let paper ← ofExcept (PrivateCalls.Compile.compileInterpreted strategies key)
  writePaper paper dest.getString

end

end Mettapedia.GSLT.Compilation.PrivateCalls.Export
