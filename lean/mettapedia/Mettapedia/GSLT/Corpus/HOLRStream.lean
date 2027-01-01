module

public import Mettapedia.GSLT.Corpus.HOLRStreamSource
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews

/-! # The ordinary sorted presentation of the HOL stream reader

Infer the sorts in the certified source rows, then restore their canonical
binding declarations. Both public projections of the module elaborator take
their values from this one checked result.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option cbv.maxSteps 8000000

namespace Mettapedia.GSLT.Corpus
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open ModuleSource
open scoped ModuleSource.ComputedViews

def holRStream : LanguageDef.Source := module_language_view% HOLRStream.language.toOption

private theorem checkedInference : CheckedViews.readOutput HOLRStream.represented = some (holRStream,[]) := by decide +kernel

private theorem checked : CheckedViews.views HOLRStream.library HOLRStream.module = some (holRStream,[]) := by
  unfold CheckedViews.views elaborateWithLogic
  have arity : BinderArity.first? (flattenRaw "HOLRStream.Format" HOLRStream.result) = none := by decide +kernel
  rw [HOLRStream.with_selected,CheckedViews.projectedValue _ _ arity,HOLRStream.result_represented]
  exact checkedInference

theorem holRStream_loaded : HOLRStream.language.toOption = some holRStream :=
  (CheckedViews.projections HOLRStream.library HOLRStream.module).1.trans (by rw [checked]; rfl)

theorem holRStream_signatures : HOLRStream.relations.toOption = some [] :=
  (CheckedViews.projections HOLRStream.library HOLRStream.module).2.trans (by rw [checked]; rfl)

end Mettapedia.GSLT.Corpus
