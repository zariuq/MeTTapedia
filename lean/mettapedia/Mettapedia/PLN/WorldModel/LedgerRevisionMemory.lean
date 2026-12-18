module

public import Mettapedia.GSLT.Scope.UpdateSquares
public import Mettapedia.PLN.WorldModel.EvidenceContracts

/-!
# What an abstraction of a ledger must remember to be compatible with revision

A ledger is a finite set of identified observations (a causal history), and
revising merges ledgers.  Which abstractions of a ledger have kernels that are
congruences for revision depends on the class of revisions.

* **Fresh evidence needs only counts.**  On ledgers disjoint from an update,
  the counts after revising factor through the counts before
  (`fresh_revision_factors`): additive revision is exact on distinct
  evidential bases.
* **Revision by every single observation needs the whole ledger.**  An
  abstraction that determines the number of recorded observations and is
  compatible with inserting each identity is injective
  (`injective_of_supports_insert`).  So no abstraction coarser than the ledger
  itself both answers counts and is compatible with every revision.
* **The ledger itself is compatible with every revision**
  (`ledger_supports_union`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.PLN.WorldModel.LedgerRevisionMemory

open Mettapedia.GSLT.Scope
open Mettapedia.PLN.WorldModel.EvidenceSpaces
open Mettapedia.PLN.WorldModel.EvidenceContracts

universe u v w

section Fresh

variable {Id : Type u} {W : Type v} [DecidableEq Id] (world : Id → W) (φ : W → Bool)

/-- **Revision by fresh evidence factors through the counts**: on ledgers
disjoint from the update, the evidence after revising is the evidence before
plus the evidence of the update. -/
theorem fresh_revision_factors (update : Finset Id) :
    SquareCloses (fun ledger : {ledger : Finset Id // Disjoint ledger update} =>
        ledgerEvidence world φ ledger.1)
      (ledgerEvidence world φ) (fun ledger => ledger.1 ∪ update) :=
  ⟨fun counts => counts + ledgerEvidence world φ update, fun ledger =>
    (ledgerEvidence_union_of_disjoint world φ ledger.2).symm⟩

end Fresh

section Memory

variable {Id : Type u} [DecidableEq Id]

/-- **The ledger itself is compatible with every revision.** -/
theorem ledger_supports_union (update : Finset Id) :
    Supports (id : Finset Id → Finset Id) (· ∪ update) :=
  ⟨(· ∪ update), fun _ => rfl⟩

/-- **Revision by every single new observation needs the whole ledger**: an abstraction
that determines the number of recorded observations and is compatible with inserting
each identity is injective. -/
theorem injective_of_supports_insert {Y : Type w} (view : Finset Id → Y)
    (counts : ∀ ⦃first second : Finset Id⦄, view first = view second →
      first.card = second.card)
    (supports : ∀ i : Id, Supports view (insert i)) :
    Function.Injective view := by
  intro first second same
  have base := counts same
  ext i
  have cards := counts ((supports i).constant same)
  by_cases hfirst : i ∈ first <;> by_cases hsecond : i ∈ second
  · exact iff_of_true hfirst hsecond
  · rw [Finset.card_insert_of_mem hfirst, Finset.card_insert_of_notMem hsecond] at cards
    exfalso
    omega
  · rw [Finset.card_insert_of_notMem hfirst, Finset.card_insert_of_mem hsecond] at cards
    exfalso
    omega
  · exact iff_of_false hfirst hsecond

end Memory

end Mettapedia.PLN.WorldModel.LedgerRevisionMemory
