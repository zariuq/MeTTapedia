module

public import Mettapedia.GSLT.Compilation.Correctness.NamedRuleControls
public import Mettapedia.GSLT.Compilation.Correctness.PresentationSteps

/-!
# A finite reply used at two binder spellings

One approved tuple is available. The normalized request and the
original request can both access it. Repeated rows remain repeated.
Changing a bound occurrence to a free name still misses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection.Controls

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open RelationReads (Use)

def submitted : Use := ⟨"tag",[request (some "x")],[request none]⟩

theorem literal_key :
    let env := RelationReads.extend .empty [submitted]
    checkStep env named.language go proof = some done ∧
    checkStep env named.toCore.language go proof = none := by
  decide +kernel

theorem scoped_key :
    let env := RelationReads.lookup .empty [submitted]
    checkStep env named.language go proof = some done ∧
    checkStep env named.toCore.language go proof = some done ∧
    env.tuples "tag" [request (some "y")] = [submitted.result] ∧
    env.tuples "tag" [atSlot "x"] = [] ∧
    env.tuples "other" submitted.request = [] := by
  decide +kernel

theorem repeated :
    (RelationReads.lookup .empty [submitted,submitted]).tuples "tag" [request none] =
      [submitted.result,submitted.result] := by
  decide +kernel

#print axioms literal_key
#print axioms scoped_key

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection.Controls
