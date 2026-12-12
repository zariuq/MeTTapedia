module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMoves
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionWire

/-!
# Descendant annotations belong to the owning occurrence

A member's coefficient and its sparse descendant annotations are a
single annotation at that member's existing slot or class. Descendant
keys use the existing logical paths and collection member selectors,
relative to the member. Shifting an enclosing slot does not relabel
the relative keys. A transfer that changes the delivered structure
must say where each supported descendant key lands.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Framework.RedexPosition (Position subtermAt)
open CollectionRoutes (Selector)
open CollectionMovement CollectionGradeGeometry WeightedCollectionMoves

structure LocalKey where
  port : Position
  member : MemberId
  deriving DecidableEq

def LocalKey.live (k : LocalKey) (p : Pattern) : Bool :=
  (subtermAt p k.port).any fun q => (memberAt q k.member).isSome

abbrev Bundle (K : Type*) [Zero K] := K × Space K LocalKey

/-- Only supported weights need a location. A missing annotation
does not say that the corresponding occurrence is absent. -/
structure Located (K : Type*) [Zero K] (p : Pattern) where
  grades : GradedAt (Bundle K) p
  reached : ∀ i j, j ∈ (grades.grade i).2.support →
    ∃ value, memberAt p i = some value ∧ j.live value = true

variable {K : Type*} [AddCommMonoid K]

private theorem bundle_ne {v : Bundle K} {k : LocalKey} (inside : k ∈ v.2.support) : v ≠ 0 := by
  intro zero
  exact Finsupp.mem_support_iff.mp inside (by rw [zero]; rfl)

noncomputable def spendLocated {p : Pattern} (s : Located K p) (pick : Pick) (used : Taken p pick) :
    Located K pick.remaining where
  grades := spend s.grades pick used
  reached := by
    intro i j hit
    have nonzero := Finsupp.mem_support_iff.mpr (bundle_ne hit)
    change i ∈ ((s.grades.grade.erase pick.origin).mapDomain (afterTake pick.origin)).support at nonzero
    obtain ⟨old,mem,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support nonzero)
    rw [Finsupp.support_erase] at mem
    have kept := (Finset.mem_erase.mp mem).1
    rw [spend_retains s.grades pick used old kept] at hit
    obtain ⟨value,atOld,localLive⟩ := s.reached old j hit
    refine ⟨value,?_,localLive⟩
    rw [taken_survivor used old kept (by simp [atOld]),atOld]

noncomputable def giveLocated {p next : Pattern} {placement : Placement} {value : Pattern}
    (s : Located K p) (placed : Added p placement value next)
    (credit : Bundle K) (fits : ∀ j ∈ credit.2.support, j.live (incomingValue p placement value) = true) :
    Located K next where
  grades := give s.grades placed credit
  reached := by
    intro i j hit
    change j ∈ ((s.grades.grade.mapDomain (afterPlace placement) +
      Finsupp.single (incoming p placement value) credit) i).2.support at hit
    rw [Finsupp.add_apply,Prod.snd_add] at hit
    rcases Finset.mem_union.mp (Finsupp.support_add hit) with old | new_
    · have kept := Finsupp.mem_support_iff.mpr (bundle_ne old)
      obtain ⟨k,inside,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support kept)
      rw [Finsupp.mapDomain_apply_of_injective (afterPlace_injective placement)] at old
      obtain ⟨before,found,here⟩ := s.reached k j old
      exact ⟨before,(added_survivor placed k (by simp [found])).trans found,here⟩
    · have atKey : i = incoming p placement value := by
        by_contra other
        exact bundle_ne new_ (Finsupp.single_eq_of_ne other)
      subst i
      rw [Finsupp.single_eq_same] at new_
      exact ⟨_,incoming_read placed,fits j new_⟩

/-- Discarding an occurrence discards its complete annotation. This is
the consuming half of the same transport, not a series of child takes. -/
theorem discard_balance {p : Pattern} (s : Located K p) (pick : Pick) (used : Taken p pick) :
    mass s.grades.grade =
      mass (spendLocated s pick used).grades.grade + s.grades.grade pick.origin :=
  spend_mass s.grades pick used

section Transfer
variable {R : Type*} [Semiring R]

/-- The selected member has a rule coefficient. Descendant weights
travel by the explicit relative-key map and are not multiplied. -/
noncomputable def delivery (c : R) (old : Bundle R) (relocate : LocalKey → LocalKey) : Bundle R :=
  (c * old.1,old.2.mapDomain relocate)

/-- A finite readiness check over the carried annotation support.
An unannotated part need not have an old-key layout at all. -/
def fits? (carrier : Pattern) (w : Space R LocalKey) (relocate : LocalKey → LocalKey) : Bool :=
  decide (∀ j ∈ w.support, (relocate j).live carrier = true)

theorem fits_exact (carrier : Pattern) (w : Space R LocalKey) (relocate : LocalKey → LocalKey) :
    fits? carrier w relocate = true ↔ ∀ j ∈ w.support, (relocate j).live carrier = true := by
  simp [fits?]

theorem delivery_fits {carrier : Pattern} (c : R) (old : Bundle R) (relocate : LocalKey → LocalKey)
    (ok : fits? carrier old.2 relocate = true) :
    ∀ j ∈ (delivery c old relocate).2.support, j.live carrier = true := by
  intro j hit
  obtain ⟨i,inside,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hit)
  exact (fits_exact ..).mp ok i inside

structure After (K : Type*) [Zero K] (m : Move) where
  source : Located K m.remaining
  target : Located K m.destination

noncomputable def transfer {p q : Pattern} (s : Located R p) (t : Located R q)
    (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (placement : Placement) (c : R) {m : Move}
    (selected : m ∈ moves carry grant p q choose placement) (relocate : LocalKey → LocalKey)
    (ok : fits? (incomingValue q placement m.delivered) (s.grades.grade m.origin).2 relocate = true) :
    After R m :=
  let facts := (moves_exact ..).mp selected
  After.mk (spendLocated s ⟨m.origin,m.selected,m.remaining⟩ (take_taken facts.1))
    (giveLocated t (placed_shape facts.2.2.2) (delivery c (s.grades.grade m.origin) relocate)
      (delivery_fits c _ relocate ok))

theorem delivery_preserves_child_mass (c : R) (old : Bundle R) (relocate : LocalKey → LocalKey) :
    mass (delivery c old relocate).2 = mass old.2 :=
  mass_reindex relocate old.2

end Transfer

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres
