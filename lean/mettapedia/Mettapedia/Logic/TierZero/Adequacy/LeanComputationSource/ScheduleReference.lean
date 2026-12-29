module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleAcceptance

/-!
# Necessity of the order test in the reference system

The declarations already in the environment determine the earlier
items. An accepted publication consumes a fresh name and an accepted
question needs its actual predecessors, even when the answer is
never published. This yields agreement for every input order.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Single)
open LeanDeclarations.Revised (Admits quotient_iff)
open MixedArticleAgreement (Action publications questions Question)
open IndependentFamilies (Sequence)
open SelectedSpine (Host)
open Execution (Checks)

namespace CanonicalSchedule

noncomputable section

def Known (t : Theory) (past : List Item) :=
  ∀ i, (∃ ci, t.env.lookup (owner i) = some ci) ↔ i ∈ past

variable {t : Theory} {past : List Item} {large : Bool} {i : Item} {xs : List Command}

theorem empty : Known .empty [] := by
  intro i
  constructor
  · rintro ⟨_,bad⟩; cases bad
  · intro bad; cases bad

theorem Known.next (current : Known t past) (admitItem : Admits .standard t (event large i)) :
    Known ((event large i).commit t) (i::past) := by
  intro j
  rw [List.mem_cons,← current j]
  constructor
  · rintro ⟨c,hit⟩
    rcases admitItem.lookup_iff.mp hit with ⟨mem,atName⟩ | prior
    · have here : owner j ∈ exports i := by
        rw [← exported large t i]
        exact List.mem_map.mpr ⟨c,mem,atName⟩
      exact .inl (by_contra fun neq => apart j i neq (included j) here)
    · exact .inr ⟨c,prior⟩
  · rintro (rfl | ⟨c,prior⟩)
    · have present := included j
      rw [← exported large t j] at present
      obtain ⟨c,mem,eq⟩ := List.mem_map.mp present
      exact ⟨_,admitItem.lookup_iff.mpr (.inl ⟨mem,eq⟩)⟩
    · exact ⟨_,admitItem.lookup_iff.mpr (.inr prior)⟩

theorem Known.free (current : Known t past) (admitItem : Admits .standard t (event large i)) :
    i ∉ past := by
  intro seen
  obtain ⟨_,hit⟩ := (current i).mpr seen
  have present := included i
  rw [← exported large t i] at present
  obtain ⟨c,mem,eq⟩ := List.mem_map.mp present
  rw [← eq,admitItem.names.1 c mem] at hit
  cases hit

theorem canonical {n : _root_.Lean.Name} {U : Nat} {A : Expr}
    (checked : Single .standard t (.axiomInfo n U A false)) :
    Revision.canonical t.revision t.env n U A := by
  cases checked with
  | assumption _ role _ _ => exact role rfl

theorem Known.eq (current : Known t past) (declared : EqInstalled t.env) :
    Item.equality ∈ past := by
  obtain ⟨_,_,_,_,_,_,_,_,hit,_⟩ := declared
  exact (current _).mp ⟨_,hit⟩

theorem Known.dependencies (current : Known t past)
    (accepted : Question .standard t (event large i)) : available past i = true := by
  cases i with
  | equality | equivalence | existence | natural => rfl
  | quotient =>
    have need := (quotient_iff.mp accepted).1.2.1
    simp [available,CanonicalSchedule.dependencies,current.eq need]
  | propositions =>
    have need := canonical accepted.2
    rw [Revision.canonical,ite_eq_right (by simp [propextName,quotSoundName] : propextName ≠ quotSoundName)] at need
    obtain ⟨_,_,eq,iff⟩ := propext_canonical_iff.mp need
    have present : Item.equivalence ∈ past := (current _).mp ⟨_,iff.1⟩
    simp [available,CanonicalSchedule.dependencies,current.eq eq,present]
  | classes =>
    have need := canonical accepted.2
    rw [Revision.canonical,ite_eq_left rfl] at need
    have inst := need.2.2
    have present : Item.quotient ∈ past := (current _).mp ⟨_,inst.2.2 _ List.mem_cons_self⟩
    simp [available,CanonicalSchedule.dependencies,current.eq inst.2.1,present]
  | choice =>
    have need := canonical accepted.2
    rw [Revision.canonical,ite_eq_right (by simp [choiceName,quotSoundName] : choiceName ≠ quotSoundName)] at need
    have ne := (choice_canonical_iff.mp need).2.2
    have present : Item.existence ∈ past := (current _).mp ⟨_,ne.1⟩
    simp [available,CanonicalSchedule.dependencies,present]

theorem necessary (current : Known t past)
    (issued : Sequence .standard t (publications (actions large xs)))
    (tested : ∀ q ∈ questions t (actions large xs), Question .standard q.1 q.2) :
    ordered past xs = true := by
  induction xs generalizing past t with
  | nil => rfl
  | cons step xs ih =>
    cases step with
    | ask i role =>
      rw [actions,questions,List.forall_mem_cons] at tested
      exact Bool.and_eq_true_iff.mpr ⟨current.dependencies tested.1,ih current issued tested.2⟩
    | publish i =>
      rw [actions,publications] at issued
      cases issued with
      | next declaration rest =>
        have old := current.dependencies (MixedArticleAgreement.question declaration)
        have unused := current.free declaration
        simp only [ordered,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
        exact ⟨⟨unused,old⟩,ih (current.next declaration) rest tested⟩

theorem agreement {N : Type} [DecidableEq N] {f : Item → N} (M : Places N)
    (one : Function.Injective f) (large : Bool) (F : Host N) (xs : List Command) :
    Checks F .open [] (article f large xs) ↔
      Sequence .standard .empty (publications (actions large xs)) ∧
        ∀ q ∈ questions .empty (actions large xs), Question .standard q.1 q.2 := by
  rw [criterion M one]
  constructor
  · intro good
    apply ((file M one large [] .empty xs).reference (StandardDirectory.initial _) rfl
      Theory.init .nil rfl ((scope_iff one large [] xs).mpr good) (space large good)).mpr
    rw [no_questions]
    intro _ none
    cases none
  · exact fun ⟨issued,tested⟩ => necessary empty issued tested

end
end CanonicalSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
