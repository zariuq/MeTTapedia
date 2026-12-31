module

public import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public meta import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public import Mettapedia.OSLF.Framework.WMCalculusLanguageDef
public meta import Mettapedia.OSLF.Framework.WMCalculusLanguageDef
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-!
# Asking about revision and observation

The first theory presents the five rewrite rules of the WM calculus.
The second gives two weather reports. A neutral report about the wind
and a contrary report about rain have different observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Product.WorldQuestions

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.Framework.WMCalculusLanguageDef

#module_file "../../../../artifacts/oslf-languages/world/WorldModel.module"

#guard match elaborateTheory WorldModel.library WorldModel.module ["WMCalculusCore"] with
  | .ok l => decide (l.types = wmCoreLanguageDef.types) &&
             decide (l.terms = coreTerms) && decide (l.rewrites = coreRules) && l.equations.isEmpty
  | .error _ => false

def forecast := moduleInput WorldModel.library WorldModel.module none

def status (term formula : String) : Option String := do
  let (l,cfg,q,t) ← (readQuestion forecast formula term ["fuel=4"]).toOption
  let answer ← (answerFor cfg l q t 8 none).toOption
  return statusKind answer

def rain := "(Extract (Revise Dawn Dusk) Rain)"
def wind := "(Extract (Revise Dawn Dusk) Wind)"

#guard status rain "(dia (rule WM_EvidenceAdd) (is (Combine (Extract Dawn Rain) (Extract Dusk Rain))))" ==
  some "established"
#guard status rain "(dia (is Support))" == some "refuted"
#guard status "(Extract Dawn Wind)" "(box (is Support))" == some "refuted"
#guard status "(Extract Dusk Wind)" "(dia (is EvidenceZero))" == some "established"
#guard status rain "(reach (Combine Support Oppose))" == some "established"
#guard status wind "(reach Oppose)" == some "established"
#guard status "(Extract (Revise Dawn Dawn) Rain)" "(reach (Combine Support Support))" == some "established"

end Mettapedia.OSLF.NativeTypes.Product.WorldQuestions
