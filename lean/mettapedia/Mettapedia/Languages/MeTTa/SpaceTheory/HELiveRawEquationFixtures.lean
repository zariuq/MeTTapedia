module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery

@[expose] public section

/-!
# Authored grounding spaces for live equation controls

Each control supplies its initial installation history explicitly. The
index is not recovered by reading the atoms of an edited space.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEquationFixtures

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)

def keys : IndexedSpaceEdits.Capabilities :=
  ⟨fun _ => .localEquality,fun left right => some (left.erase == right.erase),fun left right => left.erase == right.erase⟩

def authored (initial : List Atom) : OrderedSpaceReads.Reader :=
  let history := initial.map (IndexedSpaceEdits.Edit.add ∘ Value.ofAtom)
  let reached := IndexedSpaceEdits.replay keys history .empty
  fun profile depth target => reached.bind fun snapshot =>
    OrderedSpaceReads.editedReader keys snapshot RawBindingNarrowing.supportOrder profile depth target

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEquationFixtures

end
