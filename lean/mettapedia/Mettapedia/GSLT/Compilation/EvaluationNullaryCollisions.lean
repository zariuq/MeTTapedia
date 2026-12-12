module

public import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public import Mettapedia.GSLT.Compilation.EvaluationRegisterHygiene
public import Mettapedia.GSLT.Compilation.EvaluationSourceInventory
public import Mettapedia.GSLT.Compilation.DerivedEvaluatorCommands
public meta import Mettapedia.GSLT.Compilation.DerivedEvaluatorCommands
public meta import Mettapedia.GSLT.Compilation.EvaluationRegisterHygiene
public meta import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationSourceInventory

/-! # A guest nullary constructor sharing a generated operand spelling

The same unary value constructor works on arbitrary arguments in the source.
The emitter selects variable spellings outside the constructor namespace;
the public reader therefore keeps the original schema at both endpoints.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory.NullaryCollision
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Control.AuthoredEvaluation (deriveModule)
open LanguageDef.ModuleSource (Module Theory)

protected def source (constant : String) (variableName : String := "x") : Module :=
  let ty := [TypeDecl.plain "Term"]
  let grammar := [constructorRow constant "Term" [],constructorRow "Good" "Term" [],
    constructorRow "Box" "Term" [baseParam "content" "Term"],constructorRow "OpenBox" "Term" [baseParam "box" "Term"]]
  let r := controlRule "Unbox" [(variableName,.base "Term")] (.apply "OpenBox" [.apply "Box" [.fvar variableName]]) (.fvar variableName)
  let th : Theory := ⟨"Values",[],.extend none [.types ty,.terms grammar,.equations [],.rewrites [r]]⟩
  LanguageDef.ModuleSource.Module.mk [] "ValueLanguage" [th] (some (["Values"],[]))
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory.NullaryCollision (source)

private def strategy (c : String) := "(evaluation (values \"" ++ c ++ "\" \"Good\" \"Box\"))"

private def exercise (constant : String) (variableName : String := "x") : Option (List Bool × List PrefixVerdicts.Verdict) := do
  let src := source constant variableName
  let text := strategy constant
  let prepared ← SortedExecution.prepare? [] src text "Term" []
  let m := prepared.machine
  let out := prepared.out
  let code ← (emit m).toOption
  let raw := {m.language with «rewrites» := Administration.rawRows code}
  let l := out.entry.language.eraseBinderMetadata
  let n := out.code.layout
  let c := Pattern.apply constant []
  let a := Pattern.apply "Good" []
  let box := fun x => Pattern.apply "Box" [x]
  let defined := fun t => m.spec.declaration.isValue t
  let ask := fun t => out.target.reach RelationEnv.empty [] (load n "Term" t) (value n "Term" t) 48 8
  let sorted := LanguageDef.WellSorted.checkOpenPatternWellSorted l LanguageDef.WellSorted.FreeTypeContext.empty [] (.base out.code.sort)
  guard ([box c,box a].all defined && [load n "Term" (box c),load n "Term" (box a),value n "Term" (box c),value n "Term" (box a)].all sorted)
  let unbox := Pattern.apply "OpenBox" [box a]
  let forward := fun goal => out.target.reach RelationEnv.empty [] (load n "Term" unbox) (value n "Term" goal) 48 10
  return ([SortedExecution.check m n raw "Term",SortedExecution.check m n l "Term"],[ask (box c),ask (box a),forward a,forward c])

#guard exercise "Other" == some ([true,true],[.yes,.yes,.yes,.no])
#guard exercise "operand0" == some ([true,true],[.yes,.yes,.yes,.no])
#guard exercise "v" == some ([true,true],[.yes,.yes,.yes,.no])
#guard exercise "continuation" == some ([true,true],[.yes,.yes,.yes,.no])
#guard exercise "Other" "CekHalt_Term" == some ([true,true],[.yes,.yes,.yes,.no])

namespace Printed
def module := source "operand0" "CekHalt_Term"
def library : ModuleProgram.Library := []
end Printed

open scoped Mettapedia.GSLT.Compilation.DerivedEvaluator.Commands
#guard_msgs (drop info) in
#derive_evaluator Printed "(evaluation (values \"operand0\" \"Good\" \"Box\"))"

#print axioms operand_avoids_labels
#print axioms continuation_avoids_labels
#print axioms halt_avoids_labels
#print axioms wrapper_avoids_labels
#print axioms guest_identifier_avoids_control
#print axioms old_spelling_when_free
#print axioms Layout.wrapperName_fresh

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory.NullaryCollision
