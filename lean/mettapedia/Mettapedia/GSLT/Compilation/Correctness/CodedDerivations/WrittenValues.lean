module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Derivations
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Derivations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories

/-!
# Values that are computed once

A theorem of the form `f x = v`, where `v` is large, needs `v` as a term. `evaluated% t` stands for the value of the
closed term `t`, written out. It proves nothing: that `t` has this value is a statement for the kernel, and further
theorems start from the value. Here it is used for tables, clauses and derivations in numbers.
-/

set_option autoImplicit false

public meta section

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Lean Elab
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories

instance {A B : Type} [ToExpr A] [ToExpr B] : ToExpr (A ⊕ B) where
  toExpr
    | .inl a => mkApp3 (mkConst ``Sum.inl [.zero, .zero]) (toTypeExpr A) (toTypeExpr B) (toExpr a)
    | .inr b => mkApp3 (mkConst ``Sum.inr [.zero, .zero]) (toTypeExpr A) (toTypeExpr B) (toExpr b)
  toTypeExpr := mkApp2 (mkConst ``Sum [.zero, .zero]) (toTypeExpr A) (toTypeExpr B)

deriving instance ToExpr for SignatureIndexedABT.Term, SignatureIndexedABT.Fields
deriving instance ToExpr for SortCode
deriving instance ToExpr for HeadCode
deriving instance ToExpr for OperationCode
deriving instance ToExpr for PremiseCode
deriving instance ToExpr for InferenceCode
deriving instance ToExpr for DefinitionCode
deriving instance ToExpr for Step
deriving instance ToExpr for Derivation, Derivations

/-- `evaluated% t` stands for the value of `t`, written out. -/
elab "evaluated% " t:term:max : term <= expected => do
  let term ← Term.elabTermEnsuringType t (some expected)
  Term.synthesizeSyntheticMVarsNoPostponing
  let quoted ← Meta.mkAppM ``ToExpr.toExpr #[← instantiateMVars term]
  unsafe Meta.evalExpr Lean.Expr (mkConst ``Lean.Expr) quoted (checkMeta := false)

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

end
