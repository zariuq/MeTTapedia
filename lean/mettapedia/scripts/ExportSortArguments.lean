import Mettapedia.GSLT.Compilation.Correctness.SortEvidence
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
import Mettapedia.Validation.GSLT.KernelSorts
import Lean.Data.Json

/-!
Run `lake env lean --run scripts/ExportSortArguments.lean` from the Lean
package. Each declaration contributes one JSON object. Groups list the
uses with inferred or explicit arguments, including judgment heads, in source preorder.
Sites start at zero in the linked signature of each receiving module.
-/

set_option autoImplicit false

namespace ExportSortArguments

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../metta/gslt/module/KernelPrim.module"
#module_file "../../../metta/gslt/examples/SortParameters.module"
#module_file "../../../metta/gslt/examples/SortParameterContexts.module"
#module_file "../../../metta/gslt/examples/ImportedSortParameters.module"
#module_file "../../../metta/gslt/module/LeanKernel.module"
end

open Mettapedia.GSLT.Compilation.Correctness.SortEvidence
open Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode (Context)
open Mettapedia.GSLT.LanguageDef.Parametric (SortExpr)
open Lean (Json toJson)

def sortJson : SortExpr String → Json
  | .param x => .mkObj [("param",.str x)]
  | .con c args => .mkObj [("head",.str c), ("args",toJson (args.map sortJson))]
  | .arrow a b => .mkObj [("arrow",.arr #[sortJson a,sortJson b])]
  | .multiBinder a => .mkObj [("multiBinder",sortJson a)]
  | .collection kind a =>
    let head := match kind with
      | .vec => "Vec"
      | .hashSet => "HashSet"
      | .hashBag => "HashBag"
    .mkObj [("collection",.str head),("element",sortJson a)]

def groupJson (g : Group) : Json :=
  .mkObj [("name",.str g.1), ("sorts",toJson (g.2.map sortJson))]

def emit (source : String) (input : Except String Context) : IO (Array Json) := do
  let c ← IO.ofExcept input
  let d := c.signature
  let mut result := #[]
  for r in d.rules, site in [0:d.rules.length] do
    let label := r.body.label
    let gs ← IO.ofExcept ((ruleGroups d r).mapError fun msg => s!"{source} {label} {msg}")
    result := result.push (Json.mkObj [
      ("module",.str source), ("site",toJson site), ("rule",.str label),
      ("groups",toJson ((polymorphic gs).map groupJson))])
  return result

def exportAll : IO Json := do
  let base ← emit "SortParameters" SortParameters.language
  let scopedRules ← emit "SortParameterContexts" SortParameterContexts.language
  let linked ← emit "ImportedSortParameters" ImportedSortParameters.language
  let checker ← emit "LeanKernel" (LeanKernel.language.bind
    Mettapedia.Validation.GSLT.KernelSorts.usingEnvironment)
  return .arr (base ++ scopedRules ++ linked ++ checker)

end ExportSortArguments

def main : IO Unit := do
  IO.println (← ExportSortArguments.exportAll).compress
