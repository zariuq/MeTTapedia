import Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT
import Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows

/-! # Operational correspondence on the elaborator's own presentation

The module reader certifies its loaded value and its reduced core as
optional views. These two certificates suffice to remove the explicit
binding-declaration attachment from compiler results.
-/
namespace Mettapedia.GSLT.Compilation.ElaboratedOperationalCorrespondence

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (withCoreDeclarations)
open Mettapedia.GSLT.LanguageDef.ModuleSource (elaborate)
open Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows (withCoreDeclarations_elaborate)
open Uniform.CompiledGSLT (RunsAsSortedGSLT)

variable {language core canonical declared : LanguageDef}

theorem declarations {library module}
    (loaded : (elaborate library module).toOption = some language)
    (reduced : language.toCore.toOption.map (·.language) = some core) :
    withCoreDeclarations language core = language := by
  have parsed : elaborate library module = .ok language := by
    cases h : elaborate library module with
    | error _ => simp [h,Except.toOption] at loaded
    | ok lang => exact congrArg Except.ok (Option.some.inj (by simpa only [h,Except.toOption] using loaded))
  cases h : language.toCore with
  | error _ => simp [h,Except.toOption] at reduced
  | ok value =>
    have same : value.language = core := Option.some.inj (by simpa only [h,Except.toOption,Option.map_some] using reduced)
    exact same ▸ withCoreDeclarations_elaborate parsed h

theorem from_views {library module} {env : RelationEnv} {type : TypeExpr} {supply : List String}
    (loaded : (elaborate library module).toOption = some language)
    (reduced : language.toCore.toOption.map (·.language) = some core)
    (binderView : (withCoreDeclarations language core).eraseBinderMetadata = declared)
    (sourceView : language.eraseBinderMetadata = canonical)
    (verified : RunsAsSortedGSLT env (withCoreDeclarations language core) declared type supply) :
    RunsAsSortedGSLT env language canonical type supply := by
  have installed := declarations loaded reduced
  rw [installed] at binderView verified
  exact (binderView.symm.trans sourceView) ▸ verified

end Mettapedia.GSLT.Compilation.ElaboratedOperationalCorrespondence
