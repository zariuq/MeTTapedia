module

public import Mettapedia.GSLT.Compilation.EvaluationScopedContraction
public meta import Mettapedia.GSLT.Compilation.EvaluationScopedContraction
public import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public meta import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # Scope-sensitive beta at a supplied ambient binder

The argument refers to the caller's binder. Inserting that argument beneath
a retained lambda raises its index. Both displayed results are well typed
at the caller's context, so typing alone cannot distinguish capture.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.ScopedContraction.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Examples

def lam (p : Pattern) := Pattern.apply "Lam" [.lambda none p]

/-- The caller index crosses the retained binder for every ambient index. -/
theorem caller_under_retained_lambda (index : Nat) :
    Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVar (.bvar index) (lam (.bvar 1)) = lam (.bvar (index + 1)) := by
  simp [lam,Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVar,Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVarAt,
    Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars]

private def openBeta : Option (List PrefixVerdicts.Verdict) := do
  let guest ← (ModuleProgram.compileAt [] CallByValue.module (.base "Term") []).toOption
  let m ← (deriveModule [] CallByValue.module cbv).toOption
  let code ← (emit m).toOption
  let r ← m.language.rewrites[0]?
  guard (reads code.layout r 0 "Term" && r.name == "Beta")
  let ctx := [TypeExpr.base "Term"]
  let s := Pattern.apply "App" [lam (lam (.bvar 1)),.bvar 0]
  let correct := lam (.bvar 1)
  let captured := lam (.bvar 0)
  let well := LanguageDef.WellSorted.checkOpenPatternWellSorted guest.entry.language.eraseBinderMetadata
    LanguageDef.WellSorted.FreeTypeContext.empty ctx (.base "Term")
  guard ([s,correct,captured].all well)
  let ask := fun t => guest.askMove RelationEnv.empty ctx s t 64
  return [ask correct,ask captured]

#guard openBeta == some [.yes,.no]
#print axioms match_list
#print axioms reduct
#print axioms fires_iff
#print axioms step_iff

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.ScopedContraction.Controls
