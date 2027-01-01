module

import all Init.Data.Repr
public import Mettapedia.OSLF.Framework.ObserverMixedHeadCheck
public import Mettapedia.OSLF.Framework.ObserverMultipleControls

/-!
# A rho extension with every ordinary declaration opened

The presentation is rho together with the previously declared multiple
receiver. The original communication and recursive congruence rules stay
in the presentation. This file checks coverage once for all terms of
the fragment, independently of any premise evaluator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

open Mettapedia.GSLT.LanguageDef.WellSorted

namespace Witness

open Many.Controls (declaration field language)

def heads := ["PZero","PDrop","NQuote","POutput","PInput","ReceiveMany"]
def extensions := Many.extension language .hashBag heads ["Proc"] [0,2]

theorem validated : extensions.validate.isEmpty = true := by decide +kernel

theorem covers : Covers language extensions .hashBag [0,2] := by
  refine ⟨?_,⟨Rho.site,?_⟩,?_,⟨"Proc",?_⟩⟩
  · exact heads_of_check (candidates := [Rho.site,field.site]) (by decide +kernel)
  · unfold Isolated; decide +kernel
  · intro n h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl <;> exact ⟨field, by unfold Isolated; decide +kernel⟩
  · unfold Isolated; decide +kernel

end Witness

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

