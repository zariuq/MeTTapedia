module

public import Mettapedia.Languages.MeTTa.HE.ScopedInvocationSupport

/-!
# Checked search of bounded scoped invocations

Use the same ordered selector as for literal reads. A scoped read supplies
every legal family over the chosen alphabet, at each actual use of the
query. The result is the complete bounded source relation when every
reached comparison is covered.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.ScopedInvocationSearch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval (invocationTypeScope)
open Spec.Eval.Completed (Frame Policy)
open ScopedInvocationSupport (boundedLookup)
open CheckedInvocationSelection (Lookup Profile TypeBatches)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)

def reader (alphabet scope : List String) (space : Space) : Lookup (boundedLookup alphabet scope space) where
  query bindings subject expected :=
    ⟨ScopedTypeCatalogue.lookup alphabet scope space bindings subject expected,
      ScopedTypeCatalogue.lookup_iff alphabet scope space bindings subject expected⟩

def selectWith (batches : TypeBatches) (alphabet : List String) (profile : Profile) (space : Space) (p : Policy)
    (live : List Atom) (scope : List String) (operator : Atom) (operands : List Atom) (expected : Atom)
    (before : Frame) (allowance : Nat) :
    Option (Cover (profile.service.selection space (boundedLookup alphabet) p live scope
      (.expression (operator :: operands)) operator expected before)) :=
  CheckedInvocationSelection.selectWith batches profile space (boundedLookup alphabet) p live scope operator operands
    expected before allowance (reader alphabet (invocationTypeScope scope live (.expression (operator :: operands))
      expected before.bindings) space)

abbrev select := selectWith .singleton

end Mettapedia.Languages.MeTTa.HE.ScopedInvocationSearch
