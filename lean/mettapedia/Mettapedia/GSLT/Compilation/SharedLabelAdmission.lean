module

public import Mettapedia.GSLT.Compilation.ModuleProgram
public meta import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-! # A rule variable and a constructor with the same spelling

A variable declared in the rule telescope can share a spelling with
a constructor. Elaboration can infer that declaration from the field.
An unresolved occurrence in a raw pattern and an unused declaration
that shadows a constructor are distinct errors.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.SharedLabelAdmission

open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.ModuleSource

def fixture (v : String) (declared : List String := [v]) : ModuleData :=
  let t := TypeExpr.base "Tm"
  let ctx : GrammarRule := { label := "ctx", category := "Ctx", params := [.simple "t" t], syntaxPattern := [] }
  let tag : GrammarRule := { label := "tag", category := "Tm", params := [.simple "t" t], syntaxPattern := [] }
  let r : RewriteRule := { name := "Unwrap", typeContext := declared.map (·,t), premises := [],
                           left := .apply "tag" [.fvar v], right := .fvar v }
  { imports := [], name := "Shared", theories := [⟨"Theory",[],.extend none
    [.types [⟨"Tm",.ast⟩,⟨"Ctx",.ast⟩],.terms [ctx,tag],.rewrites [r]]⟩], entry := some (["Theory"],[]) }

def diagnostics (v : String) (declared : List String := [v]) : Option (List String) :=
  (elaborate [] (fixture v declared)).toOption.map (fun l => l.validate.map (·.message))


def schema (m : ModuleData) :=
  (elaborate [] m).toOption.map fun l =>
    l.rewrites.map fun r => (r.typeContext, r.left, r.right)

set_option maxHeartbeats 2400000 in
theorem shared_label :
    diagnostics "ctx" = some [] ∧ diagnostics "contextFn" = some [] ∧
    schema (fixture "ctx") =
      some [([("ctx", .base "Tm")], .apply "tag" [.fvar "ctx"], .fvar "ctx")] ∧
    schema (fixture "ctx" []) = schema (fixture "ctx") := by
  decide_cbv

set_option maxHeartbeats 1000000 in
theorem unused_shadow :
    diagnostics "contextFn" ["contextFn","ctx"] =
      some ["unused variable `ctx` shadows a constructor label"] := by
  decide_cbv

theorem unresolved :
    (LanguageDef.Source.validateRulePatterns "Unwrap" ["ctx","tag"] [] []
      (.apply "tag" [.fvar "ctx"]) (.fvar "ctx")).map (·.message) =
    ["pattern variable `ctx` collides with declared constructor label `ctx` (silent wildcard)"] := by
  decide_cbv

#guard (ModuleProgram.compileAt [] (fixture "ctx") (.base "Tm") []).toOption.isSome
#guard (ModuleProgram.compileAt [] (fixture "ctx" []) (.base "Tm") []).toOption.isSome
#guard (ModuleProgram.compileAt [] (fixture "contextFn") (.base "Tm") []).toOption.isSome
#guard (ModuleProgram.compileAt [] (fixture "contextFn" ["contextFn","ctx"]) (.base "Tm") []
  matches .error .presentation)

#print axioms shared_label
#print axioms unused_shadow
#print axioms unresolved

end Mettapedia.GSLT.Compilation.SharedLabelAdmission
