module

public import Mettapedia.Languages.Megalodon.SourceTermFragment
public import Mettapedia.Languages.Megalodon.SourceDefinitionInvariant
public import Mettapedia.Languages.Megalodon.SortedABTRefinement

/-!
# Source substitution through the shared all-sort binder machinery

The common ABT operation weakens every free variable sort beneath a binder, and
native term substitution is that operation (`SortedABTRefinement.encode_instantiate`).
The traversal of the publication stops at type applications and type
abstractions. On the Megalodon source term fragment, and on terms whose
polymorphic regions are closed, it agrees with both, for arbitrary replacements.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.SourceBinderRefinement
open MathdataKernel SortedABTRefinement
open Mettapedia.GSLT.LanguageDef.SortedSignatureIndexedABT

/-- The shared capture-avoiding substitution and the independent publication
traversal coincide on the entire source fragment, not only closed examples. -/
theorem publication_uses_all_sorts {body : Tm} (admitted : SourceTermFragment.Term body) (replacement : Tm) :
    Term.substituteTop .term (encode replacement) (encode body) =
      encode (SourceTermFragment.publicationSubstitute 0 replacement body) := by
  rw [← encode_instantiate, Tm.instantiate, SourceTermFragment.substitution_agrees admitted]

/-- The same holds after definition expansion. The invariant concerns term closure of polymorphic regions,
not their absence. -/
theorem protected_publication_uses_all_sorts {body : Tm}
    (safe : SourceScopeInvariant.Protected body) (replacement : Tm) :
    Term.substituteTop .term (encode replacement) (encode body) =
      encode (SourceTermFragment.publicationSubstitute 0 replacement body) := by
  rw [← encode_instantiate, Tm.instantiate, SourceScopeInvariant.publication_substitution_agrees safe]

theorem normalized_publication_uses_all_sorts {environment : Environment}
    (definitions : SourceScopeInvariant.Definitions environment) {body result : Tm}
    (safe : SourceScopeInvariant.Protected body) (fuel : Nat)
    (normalized : MathdataKernel.normalize environment fuel body = some result) (replacement : Tm) :
    Term.substituteTop .term (encode replacement) (encode result) =
      encode (SourceTermFragment.publicationSubstitute 0 replacement result) :=
  protected_publication_uses_all_sorts
    ((SourceScopeInvariant.full_normalize_invariants definitions fuel normalized).2 safe) replacement

end Mettapedia.Languages.Megalodon.SourceBinderRefinement
