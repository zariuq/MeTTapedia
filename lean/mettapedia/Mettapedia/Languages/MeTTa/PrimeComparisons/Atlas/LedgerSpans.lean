module

public import Mettapedia.GSLT.Core.RelationPresentation
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerRevision

/-!
# Comparison: which ledger relations are graphs of functions

A proof-relevant relation (a span) is the companion of a function, i.e. has a
tight representation in the equipment, exactly when it is total and
deterministic on target/witness pairs
(`RelationPresentation.Rel.representable_iff_total_and_deterministic`).  The
equipment's choice relation, which reaches two targets from one source, is the
standard counterexample (`RelationPresentation.Canary.choice_not_representable`).
On the ledger example:

* **Ledgers to counts is a function**, represented by its graph
  (`counts_representable`).
* **Counts to ledgers is not**: the counts `(1, 0)` relate to the two ledgers
  `{0}` and `{1}` (`ledgersOf_not_representable`).  This is the choice relation
  on the ledger example.
* **One endpoint, two witnesses.**  The arrival orders of the full ledger
  relate the single source to the single ledger `{0, 1}` by the two orders
  `[0, 1]` and `[1, 0]`.  The relation is total (`arrivals_total`), reaches
  only that ledger (`arrivals_target`), and is still not representable,
  because determinism counts witnesses as well as targets
  (`arrivals_not_representable`).  Forgetting the order leaves the graph of a
  constant map, which is represented (`arrivalEndpoint_representable`).

So a tight arrow keeps one endpoint per source and drops the alternatives,
both alternative targets and alternative witnesses; the loose relation keeps
both.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerSpans

open Mettapedia.GSLT.RelationPresentation
open Mettapedia.GSLT.LooseRelationEquipment
open Mettapedia.PLN.WorldModel.EvidenceSpaces
open Mettapedia.PLN.WorldModel.EvidenceContracts
open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerRevision

/-- **Ledgers to their counts**, as the graph of a function. -/
def countsOf : GSLT.RelationPresentation.Rel (Finset (Fin 2)) (Evidence ℕ) := GSLT.RelationPresentation.Rel.graph (ledgerEvidence world holds)

/-- **The count map is represented.** -/
theorem counts_representable : Nonempty (GSLT.RelationPresentation.Rel.Representation countsOf) :=
  ⟨GSLT.RelationPresentation.Rel.graphRepresentation _⟩

/-- **Counts to the ledgers that have them.** -/
def ledgersOf : GSLT.RelationPresentation.Rel (Evidence ℕ) (Finset (Fin 2)) where
  evidence counts ledger := PLift (ledgerEvidence world holds ledger = counts)

/-- **Counts to ledgers is not represented**: one count pair, two ledgers. -/
theorem ledgersOf_not_representable : ¬ Nonempty (GSLT.RelationPresentation.Rel.Representation ledgersOf) := by
  intro representable
  have deterministic :=
    ((GSLT.RelationPresentation.Rel.representable_iff_total_and_deterministic ledgersOf).mp representable).2
  have same := @Subsingleton.elim _ (deterministic (⟨1, 0⟩ : Evidence ℕ))
    ⟨({0} : Finset (Fin 2)), ⟨by ext <;> decide⟩⟩ ⟨({1} : Finset (Fin 2)), ⟨by ext <;> decide⟩⟩
  exact absurd (congrArg Sigma.fst same) (by decide)

/-- **The arrival orders of the full ledger**: lists without repetition that
list every observation. -/
def arrivals : GSLT.RelationPresentation.Rel Unit (Finset (Fin 2)) where
  evidence _ ledger :=
    {order : List (Fin 2) // order.Nodup ∧ order.toFinset = ledger ∧ ledger = Finset.univ}

/-- **The arrivals are total.** -/
theorem arrivals_total : Total arrivals.toLoose :=
  fun _ => ⟨⟨(Finset.univ : Finset (Fin 2)), ⟨[0, 1], by decide⟩⟩⟩

/-- **They reach only the full ledger.** -/
theorem arrivals_target {ledger : Finset (Fin 2)} (order : arrivals.evidence () ledger) :
    ledger = Finset.univ :=
  order.2.2.2

/-- **One endpoint, two witnesses: the arrivals are not represented.** -/
theorem arrivals_not_representable : ¬ Nonempty (GSLT.RelationPresentation.Rel.Representation arrivals) := by
  intro representable
  have deterministic :=
    ((GSLT.RelationPresentation.Rel.representable_iff_total_and_deterministic arrivals).mp representable).2
  have same := @Subsingleton.elim _ (deterministic ())
    ⟨(Finset.univ : Finset (Fin 2)), ⟨[0, 1], by decide⟩⟩
    ⟨(Finset.univ : Finset (Fin 2)), ⟨[1, 0], by decide⟩⟩
  have orders := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp same).2)
  exact absurd orders (by decide)

/-- **Forgetting the order**: the endpoint of the arrivals, as the graph of a
constant map. -/
def arrivalEndpoint : GSLT.RelationPresentation.Rel Unit (Finset (Fin 2)) := GSLT.RelationPresentation.Rel.graph fun _ => Finset.univ

/-- **The endpoint relation is represented.** -/
theorem arrivalEndpoint_representable : Nonempty (GSLT.RelationPresentation.Rel.Representation arrivalEndpoint) :=
  ⟨GSLT.RelationPresentation.Rel.graphRepresentation _⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerSpans
