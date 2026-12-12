module

public import Mettapedia.GSLT.Corpus.HOLRStreamDataStage
public meta import Mettapedia.GSLT.Corpus.HOLRStreamDataStage

/-! # The prefix, schema and equality stages of the HOL reader -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 8000000
namespace Mettapedia.GSLT.Corpus.HOLRStream
open Mettapedia.GSLT.LanguageDef.ModuleSource
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews
open EntryStages

def prefixCalls : List Path := [["prefix","Rules"]]
def prefixValue : Value × Nat := module_value_state% (inOrder importsOnly dataValue prefixCalls).toOption
private theorem prefixChecked : inOrder importsOnly dataValue prefixCalls = .ok prefixValue := by
  apply ok_of_toOption
  decide +kernel

def schemaCalls : List Path := [["schema","Tails"],["schema","Rules"]]
def schemaValue : Value × Nat := module_value_state% (inOrder importsOnly prefixValue schemaCalls).toOption
private theorem schemaChecked : inOrder importsOnly prefixValue schemaCalls = .ok schemaValue := by
  apply ok_of_toOption
  decide +kernel

def equalityCalls : List Path := [["equality","Rules"]]
def equalityValue : Value × Nat := module_value_state% (inOrder importsOnly schemaValue equalityCalls).toOption
private theorem equalityChecked : inOrder importsOnly schemaValue equalityCalls = .ok equalityValue := by
  apply ok_of_toOption
  decide +kernel


def fieldBindings : List (String × List Path) :=
  [("h",dataCalls),("withPrefix",prefixCalls),("withSchema",schemaCalls),("withEquality",equalityCalls)]

theorem fields_pass {out : Value × Nat} {rest : List (String × List Path)} {finish : List Path}
    (tail : run importsOnly equalityValue rest finish = .ok out) :
    run importsOnly start (fieldBindings ++ rest) finish = .ok out :=
  run_cons (x := "h") dataChecked (run_cons (x := "withPrefix") prefixChecked
    (run_cons (x := "withSchema") schemaChecked (run_cons (x := "withEquality") equalityChecked tail)))

end Mettapedia.GSLT.Corpus.HOLRStream
