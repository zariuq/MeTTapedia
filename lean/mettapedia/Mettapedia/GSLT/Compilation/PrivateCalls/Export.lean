module

public import Mettapedia.GSLT.Compilation.PrivateCalls.WordExport
meta import Mettapedia.GSLT.Compilation.PrivateCalls.WordExport
public meta import Mettapedia.GSLT.Compilation.PrivateCalls.Comparison.LazyComparison

public meta section

/-! Export a selected authored strategy for the native private-call observer.
The document and import library come from the ordinary `.module` reader. -/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Export

open Lean Elab Command

syntax (name := exportPrivateComparisonFrom) "#export_private_evaluation_from " str str str str
  (" using " "[" str,* "]")? (" observing " str)? " comparing " str : command

@[command_elab exportPrivateComparisonFrom]
unsafe def elabExportPrivateComparisonFrom : CommandElab := fun stx => do
  let `(command| #export_private_evaluation_from $file:str $target:str $mode:str $dest:str
    $[using [$roots:str,*]]? $[observing $observation:str]? comparing $comparison:str) := stx
    | throwUnsupportedSyntax
  let roots := roots.toList.flatMap fun paths => paths.getElems.toList.map (·.getString)
  let input ← loadSelection file.getString roots
  if let some query := observation then
    unless query.getString == "heads" do throwErrorAt query "expected observing \"heads\""
  let selected ← readSelection input target.getString
  let _ ← ofExcept (EvaluationLocalWords.compileAt selected.document selected.theory selected.presentation mode.getString)
  let theory ← ofExcept (EvaluationComparison.Theory.read selected.library selected.document selected.theory
    comparison.getString mode.getString (fun _ => []))
  let artifact ← ofExcept (PrivateCalls.Comparison.LazyComparison.compile theory)
  writeArtifact artifact selected.theory mode.getString dest.getString

syntax (name := exportTransformComparison) "#export_transform_strategy " str str str str
  (" using " "[" str,* "]")? " comparing " str : command

@[command_elab exportTransformComparison]
unsafe def elabExportTransformComparison : CommandElab := fun stx => do
  let `(command| #export_transform_strategy $file:str $target:str $mode:str $dest:str
    $[using [$roots:str,*]]? comparing $comparison:str) := stx
    | throwUnsupportedSyntax
  let roots := roots.toList.flatMap fun paths => paths.getElems.toList.map (·.getString)
  let input ← loadSelection file.getString roots
  let selected ← readSelection input target.getString
  let theory ← ofExcept (EvaluationComparison.Theory.read selected.library selected.document selected.theory
    comparison.getString mode.getString (fun _ => []))
  let artifact ← ofExcept (PrivateCalls.Comparison.LazyComparison.compile theory (interpret := true))
  writePaper artifact.paper dest.getString

end Mettapedia.GSLT.Compilation.PrivateCalls.Export
