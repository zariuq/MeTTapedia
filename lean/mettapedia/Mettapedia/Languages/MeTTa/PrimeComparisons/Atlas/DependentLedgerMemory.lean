module

public import Mettapedia.GSLT.Scope.DependentInterfaces
public import Mettapedia.PLN.WorldModel.LedgerRevisionMemory

/-!
# A ledger whose insertions are offered only for fresh identities

`PLN.WorldModel.LedgerRevisionMemory` shows that a memory which answers the number of recorded
observations and is compatible with inserting every identity must keep the whole ledger
(`injective_of_supports_insert`).  Here insertion of an identity is offered only while the identity is
fresh, as in an interface whose available actions depend on the state
(`GSLT.Scope.DependentInterfaces`).

* **Availability enforced by typing needs only counts** (`counts_supportsTyped`, `counts_answer`,
  `counts_coarsest`): every memory that answers counts is finer than counts, and counts are compatible
  with every insertion offered by both ledgers.  So the dependency lowers the memory from the whole ledger
  to its count.
* **Availability observed by name needs the whole ledger** (`named_forces_ledger`): which identities are
  fresh determines the ledger.
* **Plain insertion, offered everywhere, needs the whole ledger** (`plain_forces_ledger`).
* **Separating control** (`separating_control`): `{0}` and `{1}` have the same count; inserting `0`
  separates them, while no insertion offered by both does.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DependentLedgerMemory

open Mettapedia.GSLT.Scope
open Mettapedia.GSLT.Scope.DependentInterfaces

/-- Insertion of an identity is offered while the identity is fresh. -/
def fresh (ledger : Finset ℕ) (identity : ℕ) : Prop := identity ∉ ledger

/-- Record an identity. -/
def record (identity : ℕ) (ledger : Finset ℕ) : Finset ℕ := insert identity ledger

/-- The base sentences: the number of recorded observations. -/
def counted (ledger : Finset ℕ) (count : ℕ) : Prop := ledger.card = count

/-- Counts answer the base sentences. -/
theorem counts_answer : Answers counted (Finset.card : Finset ℕ → ℕ) := by
  intro x y same count
  simp only [counted, same]

/-- **Counts are compatible with every insertion offered by both ledgers.** -/
theorem counts_supportsTyped : SupportsTyped fresh record (Finset.card : Finset ℕ → ℕ) := by
  intro x y same identity freshX freshY
  simp only [record]
  rw [Finset.card_insert_of_notMem freshX, Finset.card_insert_of_notMem freshY, same]

/-- **Every memory that answers counts is finer than counts**, so under typed availability counts are
the coarsest memory. -/
theorem counts_coarsest {Y : Type*} {view : Finset ℕ → Y} (answers : Answers counted view)
    {x y : Finset ℕ} (same : view x = view y) : x.card = y.card :=
  (show y.card = x.card from (answers same x.card).mp rfl).symm

/-- **Under named availability the memory must keep the whole ledger**: the fresh identities determine
it. -/
theorem named_forces_ledger {Y : Type*} {view : Finset ℕ → Y}
    (supports : SupportsNamed fresh record view) : Function.Injective view := by
  intro x y same
  ext identity
  have freshIff := (supports same identity).1
  simp only [fresh] at freshIff
  exact not_iff_not.mp freshIff

/-- **Plain insertion, offered everywhere, needs the whole ledger.** -/
theorem plain_forces_ledger {Y : Type} {view : Finset ℕ → Y} (answers : Answers counted view)
    (supports : ∀ identity, Supports view (record identity)) : Function.Injective view :=
  PLN.WorldModel.LedgerRevisionMemory.injective_of_supports_insert view
    (fun _ _ same => counts_coarsest answers same) supports

/-- **Separating control**: `{0}` and `{1}` have the same count; inserting `0` separates them, while no
insertion offered by both does. -/
theorem separating_control :
    ({0} : Finset ℕ).card = ({1} : Finset ℕ).card ∧
      (record 0 {0}).card ≠ (record 0 {1}).card ∧
      ∀ identity, fresh {0} identity → fresh {1} identity →
        (record identity {0}).card = (record identity {1}).card := by
  refine ⟨rfl, by decide, fun identity fresh0 fresh1 => ?_⟩
  simp only [record]
  rw [Finset.card_insert_of_notMem fresh0, Finset.card_insert_of_notMem fresh1]
  rfl

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DependentLedgerMemory
