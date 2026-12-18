module

public import Mettapedia.GSLT.Scope.WorldModel
public import Mettapedia.PLN.WorldModel.LedgerRevisionMemory

/-!
# Example: a query, a revision, and an abstraction to counts

A small example for comparing abstraction functions under revision; it is not a
candidate language.

States are ledgers of two identified observations of one world in which the
property holds.  The single query reads the count pair, and revision merges
ledgers (`ledgerReading`).

* **A query is answered, and a revision changes the answer**
  (`answer_before`, `answer_after`).
* **Equal counts, different overlap.**  The ledgers `{0}` and `{1}` agree on
  every query (`agree_now`), and revising both by `{0}` separates them
  (`split_after_revision`).  So the kernel of the count abstraction is not a
  congruence for that revision (`count_view_not_supported`), and the reading
  violates the compositionality law of the world-model calculus
  (`not_reviseRespectsAgree`).  This is the evidence-ledger form of the
  hidden-coordinate counterexample `WorldModel.Hidden.revise_not_supported`.
* **The PLN evidence law on the same pair.**  Additive revision is exact for the
  disjoint pair and counts the shared observation twice for the overlapping
  one (`additive_exact_on_disjoint`, `overlap_counted_twice`): additive
  revision needs distinct evidential bases.
* **What revision needs.**  Fresh evidence needs only counts
  (`LedgerRevisionMemory.fresh_revision_factors`); revision by every single
  observation needs the ledger itself
  (`LedgerRevisionMemory.injective_of_supports_insert`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerRevision

open Mettapedia.GSLT.Scope
open Mettapedia.GSLT.Scope.WorldModel
open Mettapedia.OSLF.Framework.WMCalculusSemantics
open Mettapedia.OSLF.Framework.WMCalculusObservationalQuotient
open Mettapedia.PLN.WorldModel.EvidenceSpaces
open Mettapedia.PLN.WorldModel.EvidenceContracts

/-- Every observation records the single world. -/
def world : Fin 2 → Unit := fun _ => ()

/-- The property holds in that world. -/
def holds : Unit → Bool := fun _ => true

/-- **The ledger reading**: states are ledgers, the single query reads the count
pair of `holds`, revision merges ledgers, and evidence combines by addition. -/
def ledgerReading : WMReading (Finset (Fin 2)) Unit (Evidence ℕ) where
  revise := (· ∪ ·)
  extract ledger _ := ledgerEvidence world holds ledger
  combine := (· + ·)
  zero := 0
  world _ := ∅
  query _ := ()

/-- **A query is answered**: the ledger `{1}` holds one positive sample. -/
theorem answer_before : ledgerReading.extract {1} () = ⟨1, 0⟩ := by
  ext <;> decide

/-- **A revision changes the answer**: revising `{1}` by `{0}` gives two. -/
theorem answer_after : ledgerReading.extract (ledgerReading.revise {1} {0}) () = ⟨2, 0⟩ := by
  ext <;> decide

/-- **Equal counts**: `{0}` and `{1}` agree on every query. -/
theorem agree_now : ledgerReading.Agree .state ({0} : Finset (Fin 2)) {1} := by
  intro query
  cases query
  ext <;> decide

/-- **Different overlap**: revising both by `{0}` separates them. -/
theorem split_after_revision :
    ¬ ledgerReading.Agree .state (ledgerReading.revise {0} {0})
      (ledgerReading.revise {1} {0}) := fun agree =>
  absurd (congrArg Evidence.pos (agree ())) (by decide)

/-- **The kernel of the count abstraction is not a congruence for revision by
`{0}`.** -/
theorem count_view_not_supported :
    ¬ Supports (classOf ledgerReading) (fun ledger => ledgerReading.revise ledger {0}) :=
  not_supports_of_split (x := ({0} : Finset (Fin 2))) (y := {1})
    ((classOf_eq_iff_agree ledgerReading _ _).mpr agree_now)
    (fun same => split_after_revision ((classOf_eq_iff_agree ledgerReading _ _).mp same))

/-- **The reading violates the compositionality law of the calculus.** -/
theorem not_reviseRespectsAgree : ¬ ledgerReading.ReviseRespectsAgree := fun respects =>
  count_view_not_supported (((revisions_supported_iff ledgerReading).mpr respects).1 {0})

/-- **Additive revision is exact for the disjoint pair** `{1}`, `{0}`. -/
theorem additive_exact_on_disjoint :
    ledgerEvidence world holds {1} + ledgerEvidence world holds {0} =
      ledgerEvidence world holds ({1} ∪ {0}) :=
  (additive_revision_exact_iff_disjoint world holds {1} {0}).mpr (by decide)

/-- **and counts the overlap twice for the overlapping pair** `{0}`, `{0}`. -/
theorem overlap_counted_twice :
    ledgerEvidence world holds {0} + ledgerEvidence world holds {0} ≠
      ledgerEvidence world holds ({0} ∪ {0}) := fun exact =>
  absurd ((additive_revision_exact_iff_disjoint world holds {0} {0}).mp exact) (by decide)

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerRevision
