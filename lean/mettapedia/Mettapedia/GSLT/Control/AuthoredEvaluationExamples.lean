module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! # Authored terms and strategy texts through the derived frame machine -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Examples
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

section
#module_file "../../../../../metta/gslt/examples/evaluation/CallByValue.module"
#module_file "../../../../../metta/gslt/examples/evaluation/ShortCircuit.module"
#module_file "../../../../../metta/gslt/examples/evaluation/FairAlternatives.module"
end

def node (s : String) := Pattern.apply s []
def ok := node "Ok"
def ignored := Pattern.apply "App" [.apply "Lam" [.lambda none ok],.apply "App" [ok,ok]]
def conjunction := Pattern.apply "And" [node "False",node "Loop"]
def cbn := "(evaluation (values \"Lam\" \"Ok\") (strict \"App\" 0))"
def cbv := "(evaluation (values \"Lam\" \"Ok\") (strict \"App\" 0 1))"
def short := "(evaluation (values \"True\" \"False\" \"Boom\") (strict \"And\" 0))"
def eager := "(evaluation (values \"True\" \"False\" \"Boom\") (strict \"And\" 0 1))"

end Mettapedia.GSLT.Control.AuthoredEvaluation.Examples
