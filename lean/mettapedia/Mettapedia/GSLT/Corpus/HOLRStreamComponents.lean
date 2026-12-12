module

public import Mettapedia.GSLT.Corpus.HOLRStreamRecords
public meta import Mettapedia.GSLT.Corpus.HOLRStreamRecords

/-! # The assembled stages of the HOL reader -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 8000000
namespace Mettapedia.GSLT.Corpus.HOLRStream
open Mettapedia.GSLT.LanguageDef.ModuleSource
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews
open EntryStages

protected def trailerCalls : List Path := [["trailer","Signature"],["trailer","Format"]]
open Mettapedia.GSLT.Corpus.HOLRStream (trailerCalls)
protected def trailerValue : Value × Nat := module_value_state% (inOrder importsOnly recordsValue trailerCalls).toOption
open Mettapedia.GSLT.Corpus.HOLRStream (trailerValue)
private theorem trailerChecked : inOrder importsOnly recordsValue trailerCalls = .ok trailerValue := by
  apply ok_of_toOption
  decide +kernel

def finalCalls : List Path := [["final","Signature"],["final","Format"]]
def finalValue : Value × Nat := module_value_state% (inOrder importsOnly trailerValue finalCalls).toOption
private theorem finalChecked : inOrder importsOnly trailerValue finalCalls = .ok finalValue := by
  apply ok_of_toOption
  decide +kernel

def bindings : List (String × List Path) :=
  fieldBindings ++ (recordBindings ++ [("withTrailer",trailerCalls)])

theorem completed : run importsOnly start bindings finalCalls = .ok finalValue :=
  fields_pass (records_pass (run_cons (x := "withTrailer") trailerChecked finalChecked))

end Mettapedia.GSLT.Corpus.HOLRStream
