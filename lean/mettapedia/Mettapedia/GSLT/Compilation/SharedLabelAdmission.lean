import Mettapedia.GSLT.Compilation.ModuleProgram

/-! # A rule variable and a constructor with the same spelling

A type-correct rule is still refused when its schema variable collides
with a constructor label in the combined signature. Alpha-renaming the
variable preserves the rule's pattern while avoiding that ambiguity.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.SharedLabelAdmission

open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.ModuleSource

private def fixture (v : String) : ModuleData :=
  let t := TypeExpr.base "Tm"
  let ctx : GrammarRule := { label := "ctx", category := "Ctx", params := [.simple "t" t], syntaxPattern := [] }
  let tag : GrammarRule := { label := "tag", category := "Tm", params := [.simple "t" t], syntaxPattern := [] }
  let r : RewriteRule := { name := "Unwrap", typeContext := [(v,t)], premises := [],
                           left := .apply "tag" [.fvar v], right := .fvar v }
  { imports := [], name := "Shared", theories := [⟨"Theory",[],.extend none
    [.types [⟨"Tm",.ast⟩,⟨"Ctx",.ast⟩],.terms [ctx,tag],.rewrites [r]]⟩], entry := some (["Theory"],[]) }

private def diagnostics (v : String) : Option (List String) :=
  (elaborate [] (fixture v)).toOption.map (fun l => l.validate.map (·.message))

theorem shared_label :
    diagnostics "ctx" = some ["pattern variable `ctx` collides with declared constructor label `ctx` (silent wildcard)",
      "typeContext declares `ctx` which is also a constructor label"] ∧
    diagnostics "contextFn" = some [] := by decide_cbv

#guard (ModuleProgram.compileAt [] (fixture "ctx") (.base "Tm") [] matches .error .presentation)
#guard (ModuleProgram.compileAt [] (fixture "contextFn") (.base "Tm") []).toOption.isSome

end Mettapedia.GSLT.Compilation.SharedLabelAdmission
