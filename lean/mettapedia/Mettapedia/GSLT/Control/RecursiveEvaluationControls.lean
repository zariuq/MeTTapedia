module

public import Mettapedia.GSLT.Control.RecursiveEvaluationSearch
public meta import Mettapedia.GSLT.Control.RecursiveEvaluationSearch
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! # Two nested step premises at the public positive-search entry -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.RecursiveSearch.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open scoped LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/evaluation/RecursiveSteps.module"

private def twice (tag : String) : Pattern := .apply "Wrap" [.apply "Wrap" [.apply tag []]]
private def strategy := "(evaluation (values \"Ok\"))"
private def test (fuel : Nat) (goal : Pattern) :=
  (ask [] RecursiveSteps.module strategy RelationEnv.empty fuel (twice "Leaf") goal).toOption

#guard test 0 (twice "Leaf") = some .found
#guard test 1 (twice "Ok") = some .pending
#guard test 2 (twice "Ok") = some .pending
#guard test 3 (twice "Ok") = some .found
#guard test 3 (.apply "Ok" []) = some .pending

end Mettapedia.GSLT.Control.AuthoredEvaluation.RecursiveSearch.Controls
