module

public import Mettapedia.GSLT.Corpus.HOLRStreamInput
public meta import Mettapedia.GSLT.Corpus.HOLRStreamInput
public import Mettapedia.GSLT.LanguageDef.ModuleSource.EntryStages
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.EntryStages

/-! # The shared byte record library and HOL declarations -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 8000000
namespace Mettapedia.GSLT.Corpus.HOLRStream
open Mettapedia.GSLT.LanguageDef.ModuleSource
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews
open EntryStages

def start : Value × Nat := (inputState.1,inputState.2 + 1)
def dataCalls : List Path := [["records","Library"],["data","Data"]]
def byteLibrary : Value × Nat := module_value_state% (unary importsOnly ["records","Library"] start).toOption
private theorem byteChecked : unary importsOnly ["records","Library"] start = .ok byteLibrary := by
  apply ok_of_toOption
  decide +kernel

def dataValue : Value × Nat := module_value_state% (unary importsOnly ["data","Data"] byteLibrary).toOption
private theorem coreDataChecked : unary importsOnly ["data","Data"] byteLibrary = .ok dataValue := by
  apply ok_of_toOption
  decide +kernel

theorem dataChecked : inOrder importsOnly start dataCalls = .ok dataValue := by
  change (unary importsOnly ["records","Library"] start).bind _ = _
  rw [byteChecked]
  change (unary importsOnly ["data","Data"] byteLibrary).bind _ = _
  rw [coreDataChecked]
  rfl

end Mettapedia.GSLT.Corpus.HOLRStream
