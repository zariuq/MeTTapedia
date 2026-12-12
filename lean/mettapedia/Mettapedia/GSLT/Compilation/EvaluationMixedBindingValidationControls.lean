module

public import Mettapedia.GSLT.Compilation.EvaluationMixedBindingStatic
public import Mettapedia.GSLT.Compilation.EvaluationBindingReaderControls
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingReaderControls

/-! # Structural checks on two generated evaluator entries

The directional exchange is checked through its installed contraction. The
binding constructor has distinct binder domain, body codomain and result
sort. Mutations of the installed rows and parameter declarations separate
each static requirement.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValidationControls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (derive deriveModule)
open LanguageDef.ModuleSource

private def directional : Option (List Bool) := do
  let named ← (deriveModule [] DeclaredRewriteRuleControls.PermutingRule.module
    "(evaluation (values \"Result\" \"Nu\"))").toOption
  let m ← (derive named.language.eraseBinderMetadata named.spec).toOption
  let r ← m.language.rewrites.head?
  let code ← (emit m).toOption
  let entry ← (ModuleProgram.read [] code.module_).toOption
  let target := entry.language.eraseBinderMetadata
  let row ← target.rewrites.find? (·.name == (contractionRule code.layout r 0 "Proc" (code.layout.wrapperName r)).name)
  let badArity := {row with right := Pattern.apply (code.layout.eval "Proc") []}
  let escaped := {row with right := Pattern.fvar "rhsOnly"}
  return [mixedSourceCheck m.language m.spec, !ReferenceStep.readsByCapture row,
    target.validate.isEmpty, target.isEquationFree, target.typeNames.contains code.sort,
    (target.validateRewrite row).isEmpty, !(target.validateRewrite badArity).isEmpty,
    !(target.validateRewrite escaped).isEmpty]

private def binder : Option (List Bool) := do
  let boxes := {ReaderControls.BindingBodySorts.module with entry := some (["Boxes"],[])}
  let m ← (deriveModule [] boxes "(evaluation (values \"K\" \"Box\") (strict \"Wait\" 0))").toOption
  let code ← (emit m).toOption
  let entry ← (ModuleProgram.read [] code.module_).toOption
  let target := entry.language.eraseBinderMetadata
  let row ← target.rewrites.find? (·.name == code.layout.stem ++ "Value_Box")
  let g ← target.terms.find? (·.label == "Box")
  let badSort := {row with typeContext := ("extra",TypeExpr.base "MissingSort") :: row.typeContext}
  let withConstructor := fun (q : GrammarRule) => {target with terms := q :: target.terms.filter (·.label != q.label)}
  let withKind := fun kind => withConstructor {g with params := [.simple "f" (.arrow (.base "Key") (.collection kind (.base "Expr")))]}
  return [mixedSourceCheck m.language m.spec, target.validate.isEmpty, target.isEquationFree,
    target.typeNames.contains code.sort, row == ValueSorts.sortedValue code.layout "Object" "Box" (.base "Expr"),
    (target.validateRewrite row).isEmpty, !(target.validateRewrite badSort).isEmpty,
    !(withKind .hashBag).isEquationFree, !(withKind .hashSet).isEquationFree,
    !(withConstructor {g with algebra? := some {}}).isEquationFree]

#guard directional == some (List.replicate 8 true)
#guard binder == some (List.replicate 10 true)

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValidationControls
