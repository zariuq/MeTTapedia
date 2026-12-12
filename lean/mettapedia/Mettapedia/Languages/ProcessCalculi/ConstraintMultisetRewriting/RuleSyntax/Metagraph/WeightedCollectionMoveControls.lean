module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMorphisms
public import Mathlib.Algebra.Tropical.Basic

/-!
# Equal payloads, different consuming moves

The two bag slots have equal values but weights two and five.
Their common destination already has weight seven for that class.
The ordinary carrier is the same in both cases; the weighted
successors are not. Another move consumes a whole set class and
inserts it into an ordered gap.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMoveControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Ans Presence supportOfCount)
open CollectionMovement CollectionGradeGeometry WeightedCollectionMoves

def item := Pattern.apply "item" []
def marker := Pattern.apply "marker" []
def bag := Pattern.collection .hashBag [item,item] none
def target := Pattern.collection .hashSet [item] none
def key := MemberId.memberClass (canon item)
def carry (p : Pattern) := some p
def grant (_ _ _ _ : Pattern) := true

noncomputable def annotatedSource : GradedAt Nat bag where
  grade := Finsupp.single (.slot 0) 2 + Finsupp.single (.slot 1) 5
  supported := by
    intro i mem
    rcases Finset.mem_union.mp (Finsupp.support_add mem) with left | right
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset left)
      rfl
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset right)
      rfl

noncomputable def annotatedTarget {K : Type*} [Zero K] (w : K) : GradedAt K target where
  grade := Finsupp.single key w
  supported := by
    intro i mem
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset mem)
    simp [memberAt,target,key]

def move (i : Nat) : Move :=
  ⟨.slot i,item,item,.collection .hashBag [item] none,target⟩

theorem first : move 0 ∈ moves carry grant bag target (.member item) .member := by decide_cbv
theorem second : move 1 ∈ moves carry grant bag target (.member item) .member := by decide_cbv

noncomputable def next0 : After Nat (move 0) :=
  transfer annotatedSource (annotatedTarget 7) carry grant (.member item) .member 1 first

noncomputable def next1 : After Nat (move 1) :=
  transfer annotatedSource (annotatedTarget 7) carry grant (.member item) .member 1 second

private theorem remains0 : next0.source.grade (.slot 0) = 5 := by
  let used : Taken bag ⟨.slot 0,item,.collection .hashBag [item] none⟩ :=
    .slot _ (by decide) [] [item] item
  have rest := spend_retains annotatedSource _ used (.slot 1) (by decide)
  simpa [next0,transfer,afterTake,annotatedSource,move] using rest

private theorem remains1 : next1.source.grade (.slot 0) = 2 := by
  let used : Taken bag ⟨.slot 1,item,.collection .hashBag [item] none⟩ :=
    .slot _ (by decide) [item] [] item
  have rest := spend_retains annotatedSource _ used (.slot 0) (by decide)
  simpa [next1,transfer,afterTake,annotatedSource,move] using rest

private theorem adds0 : next0.target.grade key = 9 := by
  simp [next0,transfer,give,target,incoming,afterPlace,annotatedSource,annotatedTarget,move,key]

private theorem adds1 : next1.target.grade key = 12 := by
  simp [next1,transfer,give,target,incoming,afterPlace,annotatedSource,annotatedTarget,move,key]

theorem two_equal_slots_not_equal_weighted_results :
    (move 0).remaining = (move 1).remaining ∧ (move 0).destination = (move 1).destination ∧
    next0.source.grade (.slot 0) = 5 ∧ next1.source.grade (.slot 0) = 2 ∧
    next0.target.grade key = 9 ∧ next1.target.grade key = 12 :=
  ⟨rfl,rfl,remains0,remains1,adds0,adds1⟩

theorem coefficient_scales_only_the_credit :
    let scaled := transfer annotatedSource (annotatedTarget 7) carry grant (.member item) .member 3 first
    scaled.source.grade (.slot 0) = 5 ∧ scaled.target.grade key = 13 := by
  intro scaled
  have taken := remains0
  refine ⟨taken,?_⟩
  simp [scaled,transfer,give,target,incoming,afterPlace,annotatedSource,annotatedTarget,move,key]

theorem no_amount_from_carriers_alone :
    ¬ ∃ decode : Pattern → Pattern → Nat,
      decode (move 0).remaining (move 0).destination = next0.target.grade key ∧
      decode (move 1).remaining (move 1).destination = next1.target.grade key := by
  rintro ⟨decode,l,r⟩
  rw [adds0] at l
  rw [adds1] at r
  exact (by decide : (9 : Nat) ≠ 12) (l.symm.trans r)

theorem presence_transfer_still_has_one_class :
    let mapped := transfer (mapGrade supportOfCount annotatedSource) (mapGrade supportOfCount (annotatedTarget 7))
      carry grant (.member item) .member 1 first
    mapped.target.grade key = (1 : Presence) := by
  intro mapped
  have exact_ := (map_transfer supportOfCount annotatedSource (annotatedTarget 7) carry grant
    (.member item) .member 1 first).2
  have point := congrArg (fun x : Weights Presence => x key) exact_
  change Ans.mapK supportOfCount next0.target.grade key = mapped.target.grade key at point
  rw [← point,Ans.mapK_apply,adds0]
  rfl

/-- Under a ring annotation, zero may result from cancellation rather
than absence of the member. -/
theorem cancelled_weight_is_not_erasure :
    let result := give (annotatedTarget (1 : Int)) (.class [item] item) (-1)
    result.grade key = 0 ∧
      memberAt (.collection .hashSet (SetMemberEdits.adjoin [item] item) none) key = some (canon item) := by
  intro result
  exact ⟨by simp [result,give,target,incoming,afterPlace,key,annotatedTarget],by decide_cbv⟩

def cost (n : Nat) := MinTropical.trop (n : WithTop Nat)

/-- Idempotent addition is not itself a licence to ignore an
arrival: a lower cost improves an occupied class. -/
theorem cheaper_arrival_changes_the_class :
    let result := give (annotatedTarget (cost 10)) (.class [item] item) (cost 2)
    result.grade key = cost 2 ∧ result.grade key ≠ (annotatedTarget (cost 10)).grade key := by
  intro result
  have arithmetic : cost 10 + cost 2 = cost 2 := by decide
  have score := (set_adds_to_the_class [item] item (annotatedTarget (cost 10)) (cost 2)).trans
    (by simpa [annotatedTarget,key] using arithmetic)
  have reduced : result.grade key = cost 2 := by
    simpa [result,give,annotatedTarget,target,incoming,afterPlace,key] using score
  exact ⟨reduced,by rw [reduced]; simp [annotatedTarget]; decide⟩

def sequence := Pattern.collection .vec [marker,marker] none
noncomputable def sequenceWeights : Weights Nat := Finsupp.single (.slot 0) 6 + Finsupp.single (.slot 1) 8
noncomputable def annotatedSequence : GradedAt Nat sequence where
  grade := sequenceWeights
  supported := by
    intro i mem
    rcases Finset.mem_union.mp (Finsupp.support_add mem) with left | right
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset left)
      rfl
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset right)
      rfl

def setToGap : Move :=
  ⟨key,canon item,canon item,.collection .hashSet [] none,.collection .vec [marker,item,marker] none⟩
theorem gapIsSelected :
    setToGap ∈ moves carry grant target sequence (.member item) (.gap 1) := by decide_cbv
noncomputable def gapNext : After Nat setToGap :=
  transfer (annotatedTarget 5) annotatedSequence carry grant (.member item) (.gap 1) 1 gapIsSelected

theorem gap_keeps_weights_at_their_slots :
    gapNext.source.grade key = 0 ∧
    gapNext.target.grade (.slot 0) = 6 ∧
    gapNext.target.grade (.slot 1) = 5 ∧
    gapNext.target.grade (.slot 2) = 8 := by
  have atLeft := give_grade annotatedSequence (.vec [marker,marker] 1 item (by decide)) 5 (.slot 0)
  have atRight := give_grade annotatedSequence (.vec [marker,marker] 1 item (by decide)) 5 (.slot 1)
  have spent : gapNext.source.grade key = 0 := by
    simp [gapNext,transfer,spend,setToGap,annotatedTarget]
  refine ⟨spent,?_,?_,?_⟩
  · simpa [gapNext,transfer,give,setToGap,annotatedTarget,annotatedSequence,sequenceWeights,sequence,afterPlace,incoming] using atLeft
  · change (annotatedSequence.grade.mapDomain (afterPlace (.gap 1)) +
      Finsupp.single (MemberId.slot 1) (1 * (annotatedTarget 5).grade key) : Weights Nat) (MemberId.slot 1) = 5
    have no : MemberId.slot 1 ∉ Set.range (afterPlace (.gap 1)) := by
      rintro ⟨i,hit⟩
      cases i with
      | memberClass a => cases hit
      | slot n =>
        simp only [afterPlace,MemberId.slot.injEq] at hit
        split at hit <;> omega
    rw [Finsupp.add_apply,Finsupp.mapDomain_of_notMem_range _ _ no]
    simp [annotatedTarget]
  · simpa [gapNext,transfer,give,setToGap,annotatedTarget,annotatedSequence,sequenceWeights,sequence,afterPlace,incoming] using atRight

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMoveControls
