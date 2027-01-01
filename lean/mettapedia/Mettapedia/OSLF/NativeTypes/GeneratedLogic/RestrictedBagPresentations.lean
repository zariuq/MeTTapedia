module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagSupport

/-!
# Every typed process has an admissible reaction presentation

Expose the leading restrictions, present inaction by the empty bag,
and present a remaining singleton as a bag of one component. This
changes neither the type nor the process modulo its declared laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open ScopedBags.Frames (bag)
open ScopedBags (view)

def prepared (b : Block) (s : Pattern) := view b.unit b.restrict (canon b s)

variable {language : LanguageDef.Source} {b : Block} {s : Pattern}
    {free : FreeTypeContext} {bound : List TypeExpr}
    [laws : BlockLanguage language b]
include laws

theorem single_view (typed : HasType language free bound s (.base b.proc)) :
    HasType language free bound (bag [s]) (.base b.proc) ∧
    ProcEquiv language b free bound s (bag [s]) := by
  have members : Members language b free bound [s] := fun _ h => List.mem_singleton.mp h ▸ typed
  exact ⟨bag_typed members,.symm _ _ (bag_body_equivalent members)⟩

theorem presented {s : Pattern} {bound : List TypeExpr} (typed : HasType language free bound s (.base b.proc)) :
    HasType language free bound (view b.unit b.restrict s) (.base b.proc) ∧
    ProcEquiv language b free bound s (view b.unit b.restrict s) := by
  unfold view
  split
  · split
    · rename_i eq
      subst eq
      obtain ⟨inside,same⟩ := presented (laws.restriction_typed typed).1
      exact ⟨laws.restrict_typed inside,restrict_fill same⟩
    · exact single_view typed
  · split
    · rename_i eq
      subst eq
      have empty : Members language b free bound [] := Members.nil
      exact ⟨bag_typed empty,.symm _ _ (bag_body_equivalent empty)⟩
    · exact single_view typed
  · exact ⟨typed,.refl _⟩
  · exact single_view typed
termination_by sizeOf s

theorem prepared_equivalent {env : RelationEnv} (ok : domain language b s = true) :
    domain language b (prepared b s) = true ∧
      ObjectEquivalent env language (reading b) s (prepared b s) := by
  obtain ⟨formed,obj⟩ := admitted.mp ok
  obtain ⟨normalized,first⟩ := canon_sound (block := b) (context b) formed
  obtain ⟨typed,second⟩ := presented (b := b) normalized
  have eq : ObjectEquivalent env language (reading b) s (prepared b s) :=
    equivalent_of_sorted obj (.trans _ _ _ first second)
  exact ⟨(typedDomain.equivalent_iff eq).mp ok,eq⟩

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
