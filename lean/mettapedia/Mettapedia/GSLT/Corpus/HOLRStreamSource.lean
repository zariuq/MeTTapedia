module

public import Mettapedia.GSLT.Corpus.HOLRStreamStages

/-! # The assembled source rows before sort inference -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
namespace Mettapedia.GSLT.Corpus
open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

namespace HOLRStream

open Mettapedia.GSLT.LanguageDef.ModuleSource

/-- The selected entry value, represented before inference of rule-variable
sorts. It is the ordinary module elaborator's own input to inference. -/
def sourceRows : Except Error LanguageDef.Source := withEntry library module fun title value => .ok (represent title value)

def represented : LanguageDef.Source := module_language_view% sourceRows.toOption


set_option maxHeartbeats 16000000
set_option cbv.maxSteps 8000000

private def rawRows : Except Error LanguageDef.Source := withEntry library module fun title v => .ok (flatten title v)
private def flattened : LanguageDef.Source := module_language_view% rawRows.toOption

private theorem flat_loaded : flatten "HOLRStream.Format" result = flattened := by decide +kernel

private def normalize (l : LanguageDef.Source) : LanguageDef.Source :=
  let grammar := Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar l
  let long := Mettapedia.OSLF.MeTTaIL.CoreReduction.etaLongLanguage grammar
  let bound := Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNamesLanguage long
  CollectionLiteralKinds.rekindLanguage (Mettapedia.OSLF.MeTTaIL.CoreReduction.explicitSubstLanguage bound)

private theorem normalized : normalize flattened = represented := by decide +kernel

theorem result_represented : represent "HOLRStream.Format" result = represented :=
  (congrArg normalize flat_loaded).trans normalized

theorem represented_loaded : sourceRows.toOption = some represented := by
  rw [sourceRows,with_selected]
  exact congrArg some result_represented

end HOLRStream
end Mettapedia.GSLT.Corpus
