module

public import Mettapedia.Languages.MeTTa.HE.Spec.Type
public import Mettapedia.Languages.MeTTa.HE.TypeCheck
public import Mettapedia.Languages.MeTTa.HE.RawBindingKey
public import Mettapedia.Languages.MeTTa.HE.RawBindingReadout

/-!
# Covered singleton raw casts

A positive declarative cast does not on its own say how many records the
ordered matcher returned. The receipt retains its type occurrence family,
the covered executable word, and the independent cast derivation. The two
record presentations agree after removing repeated literal equality edges;
this is not an assertion of equality of their raw record layouts.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type (TypeCastBatchRel TypeLookupRel)

namespace RawSingletonCast

def captured (types : List Atom) : TypeLookup := fun _ _ _ => types

end RawSingletonCast

structure RawSingletonCast (space : Space) (lookup : TypeLookupRel) (value expected : Atom)
    (before selected : Bindings) : Prop where
  source : TypeCastBatchRel space value expected before [(value,selected)] (lookup := lookup)
  word : ∃ family, lookup before value expected family ∧ ∃ depth literal,
    typeCastCovered value expected space before depth (RawSingletonCast.captured family) = true ∧
    typeCast value expected space before depth (RawSingletonCast.captured family) = [(value,literal)] ∧
    RawBindingKey.key literal = RawBindingKey.key selected

theorem RawSingletonCast.stable_word {space : Space} {lookup : TypeLookupRel} {value expected : Atom}
    {before selected : Bindings} (cast : RawSingletonCast space lookup value expected before selected) :
    ∃ family depth literal, lookup before value expected family ∧ RawBindingKey.key literal = RawBindingKey.key selected ∧
      ∀ extra, typeCast value expected space before (depth + extra) (RawSingletonCast.captured family) = [(value,literal)] := by
  obtain ⟨family, read, depth, literal, covered, chosen, projected⟩ := cast.word
  exact ⟨family,depth,literal,read,projected,fun extra =>
    (typeCastCovered_stable value expected space before depth extra covered).trans chosen⟩

private theorem graphOf_without_repeated_edges (values : Spec.Eval.Entry.Value.Environment)
    (edges : List (String × String)) :
    RawBindingReadout.graphOf values edges.eraseDups = RawBindingReadout.graphOf values edges := by
  let blank : Bindings := ⟨[],edges⟩
  have reduced : (⟨[],edges.eraseDups⟩ : Bindings) = RawBindingKey.key blank := rfl
  unfold RawBindingReadout.graphOf
  dsimp only
  simp only [reduced, RawBindingKey.key_order, RawBindingKey.key_class, blank]

private theorem readout_key (record : Bindings) : RawBindingReadout.ofRecord (RawBindingKey.key record) =
    RawBindingReadout.ofRecord record := by
  unfold RawBindingReadout.ofRecord
  rw [RawBindingKey.key_assignments]
  exact graphOf_without_repeated_edges _ _

/-- The covered word and the selected source presentation induce the same
lookups and the same ordered alias classes for scope exit. -/
theorem RawSingletonCast.scope_agreement {space : Space} {lookup : TypeLookupRel} {value expected : Atom}
    {before selected : Bindings} (cast : RawSingletonCast space lookup value expected before selected) :
    ∃ family depth literal, lookup before value expected family ∧
      RawBindingReadout.ofRecord literal = RawBindingReadout.ofRecord selected ∧
      (∀ name, literal.eqClassOrdered name = selected.eqClassOrdered name) ∧
      ∀ extra, typeCast value expected space before (depth + extra) (RawSingletonCast.captured family) = [(value,literal)] := by
  obtain ⟨family,depth,literal,read,projected,agrees⟩ := cast.stable_word
  refine ⟨family,depth,literal,read,?_,?_,agrees⟩
  · rw [← readout_key literal, projected, readout_key]
  · intro name
    rw [← RawBindingKey.key_class literal, projected, RawBindingKey.key_class]

#print axioms RawSingletonCast.stable_word
#print axioms RawSingletonCast.scope_agreement

end Mettapedia.Languages.MeTTa.HE
