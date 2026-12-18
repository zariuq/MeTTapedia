module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

/-!
# The external relations of the Lean kernel presentation

These signatures supply the sorts of observations from the environment.
They introduce no transition, equation, implementation or assumed result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.KernelSorts

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric

def providers : ParametricDeclarations.Providers :=
  let ty := fun name => SortExpr.con name []
  [("text-eq",[ty "Text", ty "Text", ty "Bool"]),
   ("env-const",[ty "Name", .con "Opt" [ty "ConstInfo"]]),
   ("quot-init",[ty "Bool"]),
   ("lean-name",[ty "LeanKey", .con "Opt" [ty "Name"]]),
   ("eqns-for",[ty "Name", ty "Eqns"]),
   ("text-codes",[ty "Text", ty "Nums"]),
   ("rec-name",[ty "Name", ty "Nat", ty "Name"])]

def usingEnvironment (c : ParametricDecode.Context) : Except String ParametricDecode.Context :=
  ParametricDeclarations.withProviders c providers

end Mettapedia.Validation.GSLT.KernelSorts
