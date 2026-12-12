module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedBoundaryMoves

/-!
# An unchanged containing atom can receive more weight

Two equal roots carry weights two and five. The first is moved into
an existing class of weight seven without changing the container's
unweighted value. Exporting the class then emits weight nine, not
just the weight of the last arrival.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedBoundaryMoveControls

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions RuleDomains.Interchange RuleDomains.ClosedValues Publication
open OuterCollectionMovement WeightedBoundaryMoves WeightedCollectionMoves
open CollectionMovement.Addressing (Site)
open CollectionGradeGeometry

def item := Pattern.apply "item" []
def full := Pattern.collection .hashSet [item] none
def empty := Pattern.collection .hashSet [] none
def host (contents : Pattern) := Pattern.apply "room" [contents]
def addr : Address Nat := (2,(CollectionWire.resolve (host full) [0]).getD [])
def key := CollectionMovement.MemberId.memberClass (canon item)
def entry : Store Nat := ⟨{0,1,2},fun q => if q=2 then wire (host full) else wire item⟩
def carry (p : Pattern) := some p
def permit (_ _ _ : Pattern) := true
def allowBoth : Write Nat → Bool := fun _ => true

noncomputable def annotatedRoots : WeightedBoundaryMoves.Roots Nat Nat entry where
  grade := Finsupp.single 0 2 + Finsupp.single 1 5
  supported := by
    intro i mem
    rcases Finset.mem_union.mp (Finsupp.support_add mem) with left | right
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset left)
      decide +kernel
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset right)
      decide +kernel

noncomputable def annotatedSet : GradedAt Nat full where
  grade := Finsupp.single key 7
  supported := by
    intro i mem
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset mem)
    simp [memberAt,full,key]

def arrival : Arrival := ⟨item,full⟩
theorem chooseIn : receive item carry permit item full .member = some arrival := by decide_cbv
def inWrites : List (Write Nat) := [.erase 0,.put addr (wire full)]
def mid := (stage allowBoth entry inWrites).getD entry
theorem inBatch : Batch allowBoth entry inWrites mid := (batch_exact ..).mp (by rfl)
private def firstSite : Site anywhere entry full := ⟨addr,by decide +kernel,rfl⟩
def inwardKnowledge := [(wire item,wire item),(wire full,wire full)]

noncomputable def credited : After Nat Nat mid full :=
  received 0 addr item carry permit .member chooseIn 1 annotatedRoots annotatedSet inBatch

private theorem creditedGrade : credited.collection.grade key = 9 := by
  simp [credited,received,give,full,key,incoming,afterPlace,annotatedSet,annotatedRoots,arrival]

theorem physical_value_same_but_weight_changes :
    Fires (E:=LiteralTakePlan.E) (.parts anywhere (receivingRules item carry permit .member)) ground
      (state () [] entry) (state () inwardKnowledge mid) allowBoth ∧
    mid.label 2 = entry.label 2 ∧ mid.read (0,[]) = none ∧
    credited.roots.grade 1 = 5 ∧ credited.collection.grade key = 9 ∧
    mass credited.roots.grade + mass credited.collection.grade = mass annotatedRoots.grade + mass annotatedSet.grade := by
  have issued := publish_received 0 firstSite rfl item carry permit .member chooseIn []
    (by intro eq member; cases member) allowBoth inBatch annotatedRoots annotatedSet
  refine ⟨issued.1,rfl,rfl,?_,creditedGrade,issued.2⟩
  change (annotatedRoots.grade.erase 0) 1 = 5
  rw [Finsupp.erase_ne (by decide : (1 : Nat) ≠ 0)]
  simp [annotatedRoots]

def departure : Departure := ⟨⟨key,canon item,empty⟩,canon item⟩
theorem chooseOut : departure ∈ depart carry permit full (.member item) := by decide_cbv
def outWrites : List (Write Nat) := [.put addr (wire empty),.insert 3 (wire (canon item))]
def finish := (stage allowBoth mid outWrites).getD mid
theorem outBatch : Batch allowBoth mid outWrites finish := (batch_exact ..).mp (by rfl)
private def secondSite : Site anywhere mid full := ⟨addr,by decide +kernel,rfl⟩

noncomputable def exported : After Nat Nat finish empty :=
  departed addr 3 carry permit (.member item) chooseOut 1 credited.roots credited.collection outBatch

theorem exported_class_contains_both_contributions :
    Fires (E:=LiteralTakePlan.E) (.parts anywhere (departingRules carry permit (.member item))) ground
      (state () inwardKnowledge mid) (state () (inwardKnowledge++[(wire full,wire full)]) finish) allowBoth ∧
    finish.read (3,[]) = some (wire item) ∧ finish.read (0,[]) = none ∧
    exported.roots.grade 3 = 9 ∧ exported.collection.grade key = 0 := by
  have known : ground.Models (a:=()) (b:=()) () inwardKnowledge := by
    intro eq mem
    simp only [inwardKnowledge,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  have issued := publish_departed secondSite 3 carry permit (.member item) chooseOut inwardKnowledge known allowBoth
    outBatch credited.roots credited.collection
  have arrived := (CollectionBoundaryReadback.outward_readback outBatch).1
  have itemCanonical : canon item = item := by simp [item,canon]
  change finish.read (3,[]) = some (wire (canon item)) at arrived
  rw [itemCanonical] at arrived
  refine ⟨issued.1,arrived,rfl,?_,?_⟩
  · have old : credited.roots.grade 3 = 0 := by
      change (annotatedRoots.grade.erase 0) 3 = 0
      rw [Finsupp.erase_ne (by decide : (3 : Nat) ≠ 0)]
      simp [annotatedRoots]
    change (credited.roots.grade + Finsupp.single 3 (1 * credited.collection.grade key) : Nat →₀ Nat) 3 = 9
    simp [old,creditedGrade]
  · by_contra nonzero
    have live := exported.collection.supported key (Finsupp.mem_support_iff.mpr nonzero)
    simp [memberAt,empty,key] at live

def forbidReceiving : Write Nat → Bool
  | .erase _ => true
  | _ => false

/-- Permission to debit the root does not authorize the receive, even
when the physical receive would write the same containing value. -/
theorem late_denial_has_no_staged_weighted_successor :
    forbidReceiving (.erase 0) = true ∧ stage forbidReceiving entry inWrites = none ∧
      ¬ ∃ t, Batch forbidReceiving entry inWrites t := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨t,staged⟩
  have h := (batch_exact ..).mpr staged
  change none = some t at h
  cases h

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedBoundaryMoveControls
