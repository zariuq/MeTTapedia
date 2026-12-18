module

public import Mettapedia.GSLT.Scope.LabelledBisimulation

/-!
# Comparison: which observations make counts the coarsest memory of freshness

Fresh insertion on the ledgers of two identities, as a labelled transition
system.  Whether the identity named by a response is observed decides the
coarsest memory, the quotient by bisimilarity
(`GSLT.Scope.LabelledBisimulation`).

* **Identities observed**: `{0}` and `{1}` accept different responses, so they
  are not bisimilar, and every abstraction that keeps the observations
  separates them (`identities_observed_separate`).
* **Identities not observed**: when the environment inserts the least fresh
  identity and only the arrival of a response is observed, counts keep every
  observation (`counts_keep_unnamed_observables`), so `{0}` and `{1}` are
  bisimilar (`identities_unobserved_identify`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.FreshnessObservables

open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.GSLT.Scope.LabelledBisimulation

/-- Insertion whose response names the fresh identity. -/
def named : Labelled.{0, 0, 0} (Finset (Fin 2)) Unit (Fin 2) where
  offers ledger _ := ledger.card < 2
  accepts ledger _ identity := identity ∉ ledger
  next ledger _ _ identity _ := insert identity ledger

/-- The least identity absent from a ledger with room. -/
def leastFresh (ledger : Finset (Fin 2)) : Fin 2 := if (0 : Fin 2) ∈ ledger then 1 else 0

theorem leastFresh_fresh : ∀ ledger : Finset (Fin 2), ledger.card < 2 → leastFresh ledger ∉ ledger := by
  decide

/-- Insertion whose response only announces that an identity arrived; the
environment inserts the least fresh one. -/
def unnamed : Labelled.{0, 0, 0} (Finset (Fin 2)) Unit Unit where
  offers ledger _ := ledger.card < 2
  accepts _ _ _ := True
  next ledger _ _ _ _ := insert (leastFresh ledger) ledger

/-- **Identities observed: `{0}` and `{1}` are not bisimilar.** -/
theorem identities_observed_separate : ¬ Bisimilar named (fun _ => ()) {0} {1} := by
  rintro ⟨_, bisim, related⟩
  have accepted := congrFun (congrFun (bisim.accepts_eq related) ()) 1
  change ((1 : Fin 2) ∉ ({0} : Finset (Fin 2))) = ((1 : Fin 2) ∉ ({1} : Finset (Fin 2))) at accepted
  exact absurd (accepted ▸ (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))) (by decide)

/-- **Identities not observed: counts keep every observable.** -/
theorem counts_keep_unnamed_observables :
    KeepsObservables unnamed (fun _ => ()) Finset.card where
  observe_factors := ⟨fun _ => (), fun _ => rfl⟩
  offers_factors := ⟨fun count _ => count < 2, fun _ => rfl⟩
  accepts_factors := ⟨fun _ _ _ => True, fun _ => rfl⟩
  next_respects := by
    intro first second same _ offered offered' _ _ _
    change (insert (leastFresh first) first).card = (insert (leastFresh second) second).card
    rw [Finset.card_insert_of_notMem (leastFresh_fresh first offered),
      Finset.card_insert_of_notMem (leastFresh_fresh second offered'), same]

/-- Hence `{0}` and `{1}` are bisimilar when identities are not observed. -/
theorem identities_unobserved_identify : Bisimilar unnamed (fun _ => ()) {0} {1} :=
  ⟨_, kernel_isBisimulation counts_keep_unnamed_observables, rfl⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.FreshnessObservables
