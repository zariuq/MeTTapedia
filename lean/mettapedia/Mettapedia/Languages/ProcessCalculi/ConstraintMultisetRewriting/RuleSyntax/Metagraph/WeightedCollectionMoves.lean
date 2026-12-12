module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionGradeGeometry
public import Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra

/-!
# Annotations for consuming collection moves

Use the existing finitely supported annotation algebra at member
keys, beside the original collection. Zero does not mean absent at
this layer. A set has one coefficient per canonical class, not one
coefficient for each spelling of that class. Moving into an occupied
class adds the delivered coefficient without changing its carrier.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMoves

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space Ans)
open CollectionRoutes (Selector)
open CollectionMovement CollectionGradeGeometry

abbrev Weights (K : Type*) [Zero K] := Space K MemberId

structure GradedAt (K : Type*) [Zero K] (p : Pattern) where
  grade : Weights K
  supported : ∀ i ∈ grade.support, (memberAt p i).isSome = true

variable {K : Type*} [AddCommMonoid K]

noncomputable def spend {p : Pattern} (s : GradedAt K p) (pick : Pick) (used : Taken p pick) :
    GradedAt K pick.remaining where
  grade := (s.grade.erase pick.origin).mapDomain (afterTake pick.origin)
  supported := by
    intro i mem
    obtain ⟨j,kept,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support mem)
    rw [Finsupp.support_erase,Finset.mem_erase] at kept
    have live := s.supported j kept.2
    simpa only [taken_survivor used j kept.1 live] using live

noncomputable def give {p next : Pattern} {where_ : Placement} {value : Pattern}
    (s : GradedAt K p) (placed : Added p where_ value next) (delivered : K) :
    GradedAt K next where
  grade := s.grade.mapDomain (afterPlace where_) + Finsupp.single (incoming p where_ value) delivered
  supported := by
    intro i mem
    rcases Finset.mem_union.mp (Finsupp.support_add mem) with kept | new_
    · obtain ⟨j,old,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support kept)
      have live := s.supported j old
      simpa only [added_survivor placed j live] using live
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset new_)
      exact added_at_key placed

theorem spend_retains {p : Pattern} (s : GradedAt K p) (pick : Pick) (used : Taken p pick)
    (i : MemberId) (kept : i ≠ pick.origin) :
    (spend s pick used).grade (afterTake pick.origin i) = s.grade i := by
  change Finsupp.mapDomain _ _ _ = _
  rw [Finsupp.mapDomain_apply' {j | j ≠ pick.origin} _ ?_ (afterTake_injOn pick.origin) kept,
    Finsupp.erase_ne kept]
  intro j hit
  change j ∈ (s.grade.erase pick.origin).support at hit
  rw [Finsupp.support_erase,Finset.mem_erase] at hit
  exact hit.1

theorem give_grade {p next : Pattern} {where_ : Placement} {value : Pattern}
    (s : GradedAt K p) (placed : Added p where_ value next) (delivered : K) (i : MemberId) :
    (give s placed delivered).grade (afterPlace where_ i) =
      s.grade i + Finsupp.single (incoming p where_ value) delivered (afterPlace where_ i) := by
  rw [give,Finsupp.add_apply,Finsupp.mapDomain_apply_of_injective (afterPlace_injective where_)]

theorem set_adds_to_the_class (xs : List Pattern) (value : Pattern)
    (s : GradedAt K (.collection .hashSet xs none)) (delivered : K) :
    (give s (.class xs value) delivered).grade (.memberClass (canon value)) =
      s.grade (.memberClass (canon value)) + delivered := by
  simpa [incoming,afterPlace] using give_grade s (.class xs value) delivered (.memberClass (canon value))

theorem set_credit (xs : List Pattern) (value : Pattern)
    (s : GradedAt K (.collection .hashSet xs none)) (delivered : K) :
    (give s (.class xs value) delivered).grade =
      s.grade + Finsupp.single (.memberClass (canon value)) delivered := by
  have reindex : s.grade.mapDomain (afterPlace .member) = s.grade := by
    calc
      _ = s.grade.mapDomain id := by
        apply Finsupp.mapDomain_congr
        intro i present
        cases i with
        | slot n =>
          have live := s.supported _ present
          simp [memberAt] at live
        | memberClass a => rfl
      _ = s.grade := Finsupp.mapDomain_id
  change s.grade.mapDomain (afterPlace .member) + Finsupp.single (MemberId.memberClass (canon value)) delivered = _
  rw [reindex]

/-- At an occupied class the carrier can stay exactly the same.
The annotation is silent *only* if its own algebra absorbs the
addition there. The structural idempotence of a set does not
justify dropping the credit or skipping write authority. -/
theorem set_credit_silent_iff (xs : List Pattern) (value : Pattern)
    (s : GradedAt K (.collection .hashSet xs none)) (delivered : K) :
    (give s (.class xs value) delivered).grade = s.grade ↔
      s.grade (.memberClass (canon value)) + delivered = s.grade (.memberClass (canon value)) := by
  rw [set_credit]
  constructor
  · intro equal
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun v : Weights K => v (.memberClass (canon value))) equal
  · intro absorbed
    ext i
    by_cases same : i = .memberClass (canon value)
    · subst i; simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using absorbed
    · simp [Finsupp.single_eq_of_ne same]

noncomputable def mass {I : Type*} (v : Space K I) : K := v.sum (fun _ k => k)

@[simp] theorem mass_reindex {I J : Type*} (f : I → J) (v : Space K I) : mass (v.mapDomain f) = mass v :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

@[simp] theorem mass_single {I : Type*} (i : I) (k : K) : mass (Finsupp.single i k) = k :=
  Finsupp.sum_single_index rfl

@[simp] theorem mass_add {I : Type*} (x y : Space K I) : mass (x+y) = mass x + mass y :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem unsplit {I : Type*} [DecidableEq I] (v : Space K I) (i : I) :
    v.erase i + Finsupp.single i (v i) = v := by
  ext j
  by_cases same : j = i
  · subst j; simp
  · simp [same]

theorem mass_erase {I : Type*} [DecidableEq I] (v : Space K I) (i : I) :
    mass v = mass (v.erase i) + v i := by
  simpa using (congrArg mass (unsplit v i)).symm

theorem spend_mass {p : Pattern} (s : GradedAt K p) (pick : Pick) (used : Taken p pick) :
    mass s.grade = mass (spend s pick used).grade + s.grade pick.origin := by
  simpa [spend] using mass_erase s.grade pick.origin

theorem give_mass {p next : Pattern} {where_ : Placement} {v : Pattern}
    (s : GradedAt K p) (placed : Added p where_ v next) (delivered : K) :
    mass (give s placed delivered).grade = mass s.grade + delivered := by
  simp [give]

section Semiring

variable {R : Type*} [Semiring R]

structure After (R : Type*) [Zero R] (move : Move) where
  source : GradedAt R move.remaining
  target : GradedAt R move.destination

/-- Apply the exact selected move to its annotation fibres. A rule
coefficient scales the weight of the consumed member once. -/
noncomputable def transfer {p q : Pattern} (s : GradedAt R p) (t : GradedAt R q)
    (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : Placement) (coefficient : R) {move : Move}
    (selected : move ∈ moves carry grant p q choose where_) : After R move :=
  let facts := (moves_exact ..).mp selected
  After.mk (spend s ⟨move.origin,move.selected,move.remaining⟩ (take_taken facts.1))
    (give t (placed_shape facts.2.2.2) (coefficient * s.grade move.origin))

/-- Debit and credit are separate equalities. There is no assumed
subtraction, cancellativity, ordinary probability, or support test. -/
theorem transfer_balance {p q : Pattern} (s : GradedAt R p) (t : GradedAt R q)
    (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : Placement) (coefficient : R) {move : Move}
    (selected : move ∈ moves carry grant p q choose where_) :
    let next := transfer s t carry grant choose where_ coefficient selected
    mass s.grade = mass next.source.grade + s.grade move.origin ∧
      mass next.target.grade = mass t.grade + coefficient * s.grade move.origin := by
  dsimp only [transfer]
  exact ⟨spend_mass _ _ _,give_mass _ _ _⟩

theorem transfer_unit {p q : Pattern} (s : GradedAt R p) (t : GradedAt R q)
    (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : Placement) {move : Move} (selected : move ∈ moves carry grant p q choose where_) :
    let next := transfer s t carry grant choose where_ 1 selected
    mass s.grade + mass t.grade = mass next.source.grade + mass next.target.grade := by
  intro next
  obtain ⟨debit,credit⟩ := transfer_balance s t carry grant choose where_ 1 selected
  change mass s.grade = mass next.source.grade + s.grade move.origin at debit
  change mass next.target.grade = mass t.grade + 1 * s.grade move.origin at credit
  rw [debit,credit,one_mul]
  ac_rfl

end Semiring
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMoves
