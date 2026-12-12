module

public import Mettapedia.GSLT.Corpus.HOLRStreamFields
public meta import Mettapedia.GSLT.Corpus.HOLRStreamFields

/-! # The header and record stages of the HOL reader -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 8000000
namespace Mettapedia.GSLT.Corpus.HOLRStream
open Mettapedia.GSLT.LanguageDef.ModuleSource
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews
open EntryStages

protected def headerCalls : List Path := [["header","Signature"],["header","Format"]]
open Mettapedia.GSLT.Corpus.HOLRStream (headerCalls)
protected def headerValue : Value × Nat := module_value_state% (inOrder importsOnly equalityValue headerCalls).toOption
open Mettapedia.GSLT.Corpus.HOLRStream (headerValue)
private theorem headerChecked : inOrder importsOnly equalityValue headerCalls = .ok headerValue := by
  apply ok_of_toOption
  decide +kernel

protected def recordsCalls : List Path := [["stream","Signature"],["stream","Format"]]
open Mettapedia.GSLT.Corpus.HOLRStream (recordsCalls)
def recordsValue : Value × Nat := module_value_state% (inOrder importsOnly headerValue recordsCalls).toOption
private theorem recordsChecked : inOrder importsOnly headerValue recordsCalls = .ok recordsValue := by
  apply ok_of_toOption
  decide +kernel


def recordBindings : List (String × List Path) :=
  [("withHeader",headerCalls),("withRecords",recordsCalls)]

theorem records_pass {out : Value × Nat} {rest : List (String × List Path)} {finish : List Path}
    (tail : run importsOnly recordsValue rest finish = .ok out) :
    run importsOnly equalityValue (recordBindings ++ rest) finish = .ok out :=
  run_cons (x := "withHeader") headerChecked (run_cons (x := "withRecords") recordsChecked tail)

end Mettapedia.GSLT.Corpus.HOLRStream
