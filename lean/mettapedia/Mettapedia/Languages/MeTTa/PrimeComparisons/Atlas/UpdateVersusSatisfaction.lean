module

public import Mettapedia.GSLT.Scope.DynamicTheories
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerRevision

/-!
# Comparison: update and satisfaction on the ledger example

The count language has sentences `(q, v)`, read as "query `q` has value `v`",
over the ledgers of `Atlas.LedgerRevision`.

* **No translation of the count language makes revision by `{0}` meet the
  satisfaction condition** (`no_translation_for_overlapping_revision`):
  satisfaction would make the square of count theories commute
  (`SatisfactionSquares.squareCloses_of_satisfaction`), and the pair `{0}`,
  `{1}`, with equal counts and different overlap, breaks it.
* **The dynamic count language remembers the ledger.**  Closed under inserting
  observations, the count language meets the condition along every insertion
  (`DynamicTheories.dynamic_satisfaction`), and its theory map is injective
  (`dynamicCountTheory_injective`), by
  `LedgerRevisionMemory.injective_of_supports_insert`.
* **The available actions decide the memory.**  With no insertions available,
  the dynamic count theory identifies `{0}` and `{1}`; with every insertion it
  separates them (`actions_matter`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.UpdateVersusSatisfaction

open Mettapedia.GSLT.Scope
open Mettapedia.GSLT.Scope.SatisfactionSquares
open Mettapedia.GSLT.Scope.DynamicTheories
open Mettapedia.PLN.WorldModel.EvidenceSpaces
open Mettapedia.PLN.WorldModel.LedgerRevisionMemory
open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerRevision

/-- **The count language**: `(q, v)` holds when query `q` reads `v`. -/
abbrev countSat (ledger : Finset (Fin 2)) (sentence : Unit × Evidence ℕ) : Prop :=
  ledgerReading.extract ledger sentence.1 = sentence.2

/-- Ledgers with the same counts have the same count theory. -/
theorem countTheory_eq_of_agree {first second : Finset (Fin 2)}
    (agree : ledgerReading.Agree .state first second) :
    theory countSat first = theory countSat second := by
  ext sentence
  change ledgerReading.extract first sentence.1 = sentence.2 ↔
    ledgerReading.extract second sentence.1 = sentence.2
  rw [agree sentence.1]

/-- **No translation of the count language makes revision by `{0}` satisfy
the satisfaction condition.** -/
theorem no_translation_for_overlapping_revision (translate : Unit × Evidence ℕ → Unit × Evidence ℕ) :
    ¬ SatisfactionCondition countSat countSat translate (fun ledger => ledger ∪ {0}) := by
  intro condition
  have same := (squareCloses_of_satisfaction condition).constant
    (countTheory_eq_of_agree agree_now)
  have member := Set.ext_iff.mp same ((), ⟨1, 0⟩)
  have before : ((), (⟨1, 0⟩ : Evidence ℕ)) ∈ theory countSat ({0} ∪ {0}) := by
    change ledgerReading.extract ({0} ∪ {0}) () = ⟨1, 0⟩
    ext <;> decide
  have after : ((), (⟨1, 0⟩ : Evidence ℕ)) ∉ theory countSat ({1} ∪ {0}) := by
    change ¬ ledgerReading.extract ({1} ∪ {0}) () = ⟨1, 0⟩
    intro equal
    exact absurd (congrArg Evidence.pos equal) (by decide)
  exact after (member.mp before)

/-- Insert one identified observation. -/
def insertObservation (i : Fin 2) (ledger : Finset (Fin 2)) : Finset (Fin 2) := insert i ledger

/-- The dynamic count theory of a ledger. -/
abbrev dynamicCountTheory : Finset (Fin 2) → Set (List (Fin 2) × (Unit × Evidence ℕ)) :=
  theory (dynSat insertObservation countSat)

/-- **The dynamic count language satisfies the condition along every
insertion.** -/
theorem dynamic_count_satisfaction (i : Fin 2) :
    SatisfactionCondition (dynSat insertObservation countSat)
      (dynSat insertObservation countSat) (prefixUpdate i) (insertObservation i) :=
  dynamic_satisfaction insertObservation countSat i

/-- The dynamic count theory determines the number of recorded observations. -/
theorem card_eq_of_dynamicCountTheory {first second : Finset (Fin 2)}
    (same : dynamicCountTheory first = dynamicCountTheory second) :
    first.card = second.card := by
  have member := Set.ext_iff.mp same ([], ((), ledgerReading.extract first ()))
  have equal : ledgerReading.extract second () = ledgerReading.extract first () :=
    (member.mp rfl)
  have totals := congrArg Evidence.total equal
  change (Mettapedia.PLN.WorldModel.EvidenceContracts.ledgerEvidence world holds second).total =
    (Mettapedia.PLN.WorldModel.EvidenceContracts.ledgerEvidence world holds first).total at totals
  rw [Mettapedia.PLN.WorldModel.EvidenceContracts.ledgerEvidence_total,
    Mettapedia.PLN.WorldModel.EvidenceContracts.ledgerEvidence_total] at totals
  exact totals.symm

/-- **The dynamic count theory remembers the ledger.** -/
theorem dynamicCountTheory_injective : Function.Injective dynamicCountTheory :=
  injective_of_supports_insert dynamicCountTheory
    (fun _ _ same => card_eq_of_dynamicCountTheory same)
    (fun i => dynamic_squareCloses insertObservation countSat i)

/-- **Removing the available actions releases a distinction**: with no
insertions available, `{0}` and `{1}` have the same dynamic count theory, while
with every insertion they differ. -/
theorem actions_matter :
    theory (dynSat (restrictActions (Empty.elim : Empty → Fin 2) insertObservation) countSat)
        {0} =
      theory (dynSat (restrictActions (Empty.elim : Empty → Fin 2) insertObservation) countSat)
        {1} ∧
      dynamicCountTheory {0} ≠ dynamicCountTheory {1} := by
  constructor
  · ext ⟨us, sentence⟩
    cases us with
    | nil => exact Set.ext_iff.mp (countTheory_eq_of_agree agree_now) sentence
    | cons u _ => exact u.elim
  · intro same
    exact absurd (dynamicCountTheory_injective same) (by decide)

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.UpdateVersusSatisfaction
