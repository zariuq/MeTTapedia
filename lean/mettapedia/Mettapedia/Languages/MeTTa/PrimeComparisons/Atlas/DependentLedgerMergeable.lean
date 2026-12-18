module

public import Mettapedia.GSLT.Scope.CoarsestTypedMemory
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DependentLedgerMemory

/-!
# The fresh-insertion ledger has a coarsest memory under typed availability

`GSLT.Scope.CoarsestTypedMemory` shows that under typed availability a coarsest memory exists exactly
when mergeability is transitive.  For the ledger whose insertions are offered only for fresh identities
(`Atlas.DependentLedgerMemory`), two ledgers are mergeable exactly when they have the same count
(`mergeable_iff_card`), so mergeability is transitive and a coarsest memory exists (`coarsest_exists`):
the count.  The five-state control of `GSLT.Scope.DependentInterfaces` is the negative instance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DependentLedgerMergeable

open Mettapedia.GSLT.Scope.DependentInterfaces Mettapedia.GSLT.Scope.CoarsestTypedMemory
open DependentLedgerMemory

/-- **Two ledgers are mergeable exactly when they have the same count.** -/
theorem mergeable_iff_card (x y : Finset ℕ) :
    Mergeable fresh record counted x y ↔ x.card = y.card := by
  constructor
  · intro mergeable
    exact (show y.card = x.card from (mergeable.answers fresh record counted x.card).mp rfl).symm
  · intro same
    exact (TypedMemory.ofView fresh record counted counts_answer counts_supportsTyped).mergeable
      fresh record counted same

/-- **So a coarsest memory exists for the ledger**: mergeability is transitive. -/
theorem coarsest_exists :
    ∃ coarsest : Finset ℕ → Finset ℕ → Prop, TypedMemory fresh record counted coarsest ∧
      ∀ relation, TypedMemory fresh record counted relation →
        ∀ ⦃x y : Finset ℕ⦄, relation x y → coarsest x y :=
  (coarsest_exists_iff fresh record counted).mpr fun x y z first second =>
    (mergeable_iff_card x z).mpr
      (((mergeable_iff_card x y).mp first).trans ((mergeable_iff_card y z).mp second))

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DependentLedgerMergeable
