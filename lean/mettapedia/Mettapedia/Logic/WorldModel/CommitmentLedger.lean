module

public import Mettapedia.Logic.WorldModel.Satisfaction

/-!
# Graded commitments: a ledger over the world model of a satisfaction relation

A ledger records declared sentences with multiplicities, for instance one copy for each backing of a
commitment (`ledgerWorld`); copies need not be independent witnesses or votes.  Revision adds ledgers.
A query is answered by the support of the ledger, the sentences with at least one copy, in the world
model of the satisfaction relation.

* **The support is a revision map** into the world model of the satisfaction relation
  (`supportMap`): adding ledgers is the union of supports.  Its states are the finite bases.  Ledgers with the same support answer every
  query alike (`answer_eq_of_support_eq`), and backing an already declared sentence again changes no
  answer (`answer_add_of_support_subset`).
* **Withdrawing one copy is exact on the ledger** (`withdraw_revise`): withdrawing a copy just added
  restores the ledger.  It changes no answer while another copy remains (`answer_withdraw_of_two_le`).
* **The support alone cannot withdraw one copy** (`Control.withdrawal_not_determined_by_support`): the
  ledgers holding one and two copies of the same sentence have the same support and answer every query
  alike, yet withdrawing one copy leaves different answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.CommitmentLedger

open Set
open Mettapedia.Logic.TheoryModel
open Mettapedia.Logic.WorldModel.Satisfaction

universe uStr uSent

variable {Str : Type uStr} {Sent : Type uSent} (Sat : Str → Sent → Prop)

/-- The sentences a ledger declares at least once. -/
def support (ledger : Multiset Sent) : Set Sent := {φ | φ ∈ ledger}

/-- **The ledger world model**: ledgers of declared sentences, revised by addition, answered by their
supports. -/
@[instance_reducible]
def ledgerWorld : MonoidalWorldModel (Multiset Sent) Sent (Possibilities Str) where
  revise := (· + ·)
  empty := 0
  extract ledger query := answer Sat (support ledger) query
  revise_assoc := add_assoc
  revise_empty_left := zero_add
  revise_empty_right := add_zero

theorem support_add (first second : Multiset Sent) :
    support (first + second) = support first ∪ support second := by
  ext φ
  simp [support, Multiset.mem_add]

theorem support_zero : support (0 : Multiset Sent) = ∅ := by
  ext φ
  simp [support]

/-- **The support is a revision map** into the world model of the satisfaction relation; its states
are the finite bases. -/
def supportMap :
    @Mettapedia.Logic.WorldModel.RevisionMap (Multiset Sent) Sent (Possibilities Str) (Set Sent) Sent
      (Possibilities Str) (ledgerWorld Sat).toWorldModel (world Sat).toWorldModel :=
  letI := (ledgerWorld Sat).toWorldModel
  letI := (world Sat).toWorldModel
  { state := support
    query := id
    value := id
    observe := fun _ _ => rfl
    empty := support_zero
    revise := support_add }

/-- Ledgers with the same support answer every query alike. -/
theorem answer_eq_of_support_eq {first second : Multiset Sent} (same : support first = support second)
    (query : Sent) :
    (ledgerWorld Sat).extract first query = (ledgerWorld Sat).extract second query := by
  change answer Sat (support first) query = answer Sat (support second) query
  rw [same]

/-- **Backing a declared sentence again changes no answer.** -/
theorem answer_add_of_support_subset {ledger more : Multiset Sent} (declared : support more ⊆ support ledger)
    (query : Sent) :
    (ledgerWorld Sat).extract ((ledgerWorld Sat).revise ledger more) query =
      (ledgerWorld Sat).extract ledger query := by
  apply answer_eq_of_support_eq
  change support (ledger + more) = support ledger
  rw [support_add, union_eq_left.mpr declared]

variable [DecidableEq Sent]

/-- **Withdrawing one copy is exact on the ledger**: withdrawing a copy just added restores it. -/
theorem withdraw_revise (ledger : Multiset Sent) (sentence : Sent) :
    ((ledgerWorld Sat).revise ledger {sentence}).erase sentence = ledger := by
  change (ledger + {sentence}).erase sentence = ledger
  rw [add_comm, Multiset.singleton_add, Multiset.erase_cons_head]

/-- **Withdrawing one copy changes no answer while another copy remains.** -/
theorem answer_withdraw_of_two_le {ledger : Multiset Sent} {sentence : Sent}
    (backed : 2 ≤ ledger.count sentence) (query : Sent) :
    (ledgerWorld Sat).extract (ledger.erase sentence) query = (ledgerWorld Sat).extract ledger query := by
  apply answer_eq_of_support_eq
  ext φ
  simp only [support, mem_ofPred_eq]
  by_cases same : φ = sentence
  · subst same
    constructor
    · exact Multiset.mem_of_mem_erase
    · intro _
      rw [← Multiset.count_pos, Multiset.count_erase_self]
      omega
  · exact Multiset.mem_erase_of_ne same

/-! ## Control: the support cannot withdraw one copy -/

namespace Control

open Mettapedia.Logic.WorldModel.Satisfaction.Control

/-- The ledgers holding one and two copies of the left atom. -/
def once : Multiset Atom := {Atom.left}
def twice : Multiset Atom := {Atom.left, Atom.left}

theorem refuting_empty_left :
    (answer holds ∅ Atom.left).refuting = {(false, false), (false, true)} := by
  ext ⟨x, y⟩
  simp only [answer, mem_ofPred_eq, mem_models, mem_empty_iff_false, holds, mem_insert_iff,
    mem_singleton_iff, Prod.mk.injEq]
  cases x <;> cases y <;> simp

theorem refuting_left_left :
    (answer holds {Atom.left} Atom.left).refuting = ∅ := by
  ext ⟨x, y⟩
  simp only [answer, mem_ofPred_eq, mem_models, mem_singleton_iff, forall_eq, holds, mem_empty_iff_false,
    iff_false, not_and]
  exact fun holds' refutes => refutes holds'

/-- **The support cannot withdraw one copy**: one and two copies of the left atom have the same support
and answer every query alike, yet after withdrawing one copy the first ledger no longer entails the
left atom and the second still does. -/
theorem withdrawal_not_determined_by_support :
    support once = support twice ∧
      (∀ query, (ledgerWorld holds).extract once query = (ledgerWorld holds).extract twice query) ∧
        (ledgerWorld holds).extract (once.erase Atom.left) Atom.left ≠
          (ledgerWorld holds).extract (twice.erase Atom.left) Atom.left := by
  have same : support once = support twice := by
    ext φ
    simp [support, once, twice]
  refine ⟨same, answer_eq_of_support_eq holds same, fun equal => ?_⟩
  have refuted := congrArg Possibilities.refuting equal
  change (answer holds (support (once.erase Atom.left)) Atom.left).refuting =
    (answer holds (support (twice.erase Atom.left)) Atom.left).refuting at refuted
  have onceGone : support (once.erase Atom.left) = ∅ := by
    ext φ
    simp [support, once]
  have twiceLeft : support (twice.erase Atom.left) = {Atom.left} := by
    ext φ
    simp [support, twice]
  rw [onceGone, twiceLeft, refuting_empty_left, refuting_left_left] at refuted
  have member : ((false, false) : Bool × Bool) ∈ ({(false, false), (false, true)} : Set (Bool × Bool)) :=
    mem_insert _ _
  rw [refuted] at member
  exact member

end Control

end Mettapedia.Logic.WorldModel.CommitmentLedger
