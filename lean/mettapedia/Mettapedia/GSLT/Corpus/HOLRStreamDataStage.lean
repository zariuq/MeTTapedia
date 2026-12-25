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

/-- If the first call gives `next`, then the others are made from there. -/
private theorem inOrder_cons {theories : List (Path × Closure)} {input next : Value × Nat} {path : Path}
    (paths : List Path) (first : unary theories path input = .ok next) :
    inOrder theories input (path :: paths) = inOrder theories next paths := by
  rw [inOrder, List.foldlM_cons, first]
  rfl

/-- Both calls one after the other. The kernel does not compute them a second time. -/
theorem dataChecked : inOrder importsOnly start dataCalls = .ok dataValue :=
  (inOrder_cons _ byteChecked).trans (inOrder_cons _ coreDataChecked)

end Mettapedia.GSLT.Corpus.HOLRStream
