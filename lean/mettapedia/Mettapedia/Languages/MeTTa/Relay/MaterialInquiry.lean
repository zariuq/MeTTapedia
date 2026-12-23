module

public import Mettapedia.Languages.MeTTa.Relay.InquiryDemand
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyMaterial

/-!
# A material reading of Relay's checked two-reply family

Use the existing field interpretation, including its nonrecursive payloads
and choice of output horizons. The additional inputs are material models
for numerals and the sample type. The survey has a pair of recursive
answers for each natural request. The material position is the pair of the
request and the original branch address, not just the child's horizon.

The readout of a complete inquiry agrees with every strategy on the
complete client. This is not permission to call a withheld branch.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MaterialInquiry

open Mettapedia.TypeTheory
open MaterialSets.Hypersets
open Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths
open FamilyMeaning FamilyMeaning.TwoReplies
open InquiryDemand (Strategy inspectWith slot sample)

noncomputable section

def numbers : PresentedType ℕ := PresentedType.ordinals.{0}.relabel Equiv.ulift

variable {A : Type} (data : PresentedType A)

/-- In the first clause the whole nonrecursive payload is data. In the
second, retain the horizon and present the request type under the binder.
The child markers have no independent slots to supply. -/
def atoms : (t : Case article) → Field.Atoms (meaning.fields A t)
  | ⟨0,_⟩ =>
    (numbers.sum (fun _ => data)).relabel (Equiv.sigmaEquivProd ℕ A)
  | ⟨1,_⟩ =>
    ⟨numbers, fun _ => ⟨⟨numbers, fun _ => ⟨.unit, fun _ => .unit⟩⟩,
      fun _ => PresentedType.onePosition⟩⟩

def material : Field.Family.Material meaning (fun _ : Unit => A) where
  indices _ := numbers
  tags := PresentedType.tags _
  atoms _ := atoms data

def family (n : ℕ) : PresentedType (Tree A n) :=
  (material data).fixed () n

theorem horizon_exact {n : ℕ} (x : Tree A n) (m : ℕ) :
    (family data n).value x ∈ (family data m).carrier ↔ n = m :=
  (material data).index_iff (b := ()) x m

def read {n : ℕ} (member : {z : HSet.{0} // z ∈ (family data n).carrier}) :
    A × Inquiry.Identity n n :=
  run A n ((family data n).decode member)

theorem read_original {n : ℕ} (x : Tree A n) :
    read data (n := n) ((family data n).decode.symm x) = run A n x :=
  congrArg (fun t => (run A n t : A × Inquiry.Identity n n))
    ((family data n).decode.apply_symm_apply x)

/-- All four complete methods agree with the material reading on every
input, in the dependent answer type (not merely after projection to A). -/
theorem read_value (strategy : Strategy) {n : ℕ} (x : Tree A n) :
    read data (n := n) ((family data n).decode.symm x) =
      (inspectWith strategy).algebra.initialSection.toFun A n x := by
  rw [InquiryDemand.agrees]
  exact read_original data x

def address (k request : ℕ) (right : Bool) :=
  let d := (material data).inputs
  PresentedType.W.positionTag (PresentedType.IndexedW.tags d ())
    (PresentedType.IndexedW.slots d ()) ⟨k+1, surveyNode A k⟩ (slot request right)

variable (k : ℕ) (l : ∀ j, Tree A j) (r : ℕ → Tree A k)

theorem left_reply (request : ℕ) (z : HSet.{0}) :
    HSet.kpair (address data k request false) z ∈ (family data (k+1)).value (issue k l r) ↔
      z = (family data request).value (l request) :=
  (material data).child_iff (b := ()) (surveyNode A k) (pairOf k l r) (slot request false) z

theorem right_reply (request : ℕ) (z : HSet.{0}) :
    HSet.kpair (address data k request true) z ∈ (family data (k+1)).value (issue k l r) ↔
      z = (family data k).value (r request) :=
  (material data).child_iff (b := ()) (surveyNode A k) (pairOf k l r) (slot request true) z

theorem same_horizon_different_address :
    address data k k false ≠ address data k k true := by
  intro e
  have pos := (HSet.kpair_inj.mp (HSet.kpair_inj.mp e).2).2
  have same := (PresentedType.IndexedW.slots (material data).inputs ()
    ⟨k+1, surveyNode A k⟩).value_injective pos
  have contra := congrArg InquiryDemand.coordinate same
  exact Bool.noConfusion (congrArg Prod.snd contra)

def revised (k : ℕ) := issue k (fun j => note j j) (fun _ => note k 1)

/-- Changing a branch never observed by the method leaves the returned
evidence alone, yet a material query at the original address sees the edit. -/
theorem same_answer_changed_member :
    let m := family numbers (k+1)
    let old := m.value (sample k)
    let new := m.value (revised k)
    let row := HSet.kpair (address numbers k k true) ((family numbers k).value (note k 0))
    read numbers (n := k+1) (m.decode.symm (sample k)) =
      read numbers (n := k+1) (m.decode.symm (revised k)) ∧
      row ∈ old ∧ row ∉ new := by
  dsimp only [sample, revised]
  constructor
  · exact ((read_original numbers (sample k)).trans
      (survey_value k (fun j => note j j) (fun _ => note k 0))).trans
      ((read_original numbers (revised k)).trans
        (survey_value k (fun j => note j j) (fun _ => note k 1))).symm
  rw [right_reply, right_reply]
  refine ⟨rfl, fun h => ?_⟩
  have eq := congrArg (fun t => (run ℕ k t : ℕ × Inquiry.Identity k k))
    ((family numbers k).value_injective h)
  rw [note_value, note_value] at eq
  exact Nat.noConfusion (congrArg Prod.fst eq)

end
end Mettapedia.Languages.MeTTa.Relay.MaterialInquiry
