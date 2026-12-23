module

public import Mettapedia.Languages.MeTTa.Relay.MaterialFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyComparison
public import Mettapedia.Languages.MeTTa.Relay.MaterialInquiry

/-!
# Reading inquiry indices without an external table of horizons

The only input for the sample type is its presentation. Read the
two constructors, both dependent positions of the survey, and its
output index using the same scoped article as the inquiry example.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MaterialReadout

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths IndexedSource
open MaterialSets.Hypersets
open FamilyMeaning.TwoReplies (article)
open MaterialFormation


def noted : Row [.number] (start 1) :=
  .bind (.plain .nat) (.bind (.plain (.parameter 1 0 rfl))
     (.endAt (.next (Index.localNat (.localAt 1)) .done)))

def survey : Row [.number] (start 1) :=
  .bind (.plain .nat)
    (.bind (.each .nat
      (.pair (.recursive (.next (Index.localNat (.localAt 0)) .done))
        (.recursive (.next (Index.localNat (.localAt 2)) .done))))
     (.endAt (.next (Index.succ (.localNat (.localAt 1))) .done)))

def header : Header 1 := ⟨.bind (.head 0) .endAt,fun _ => none,.more .number (.sort 0)⟩

def rows : Rows header.roles [.number] 2
  | ⟨0,_⟩ => noted
  | ⟨1,_⟩ => survey

def chosen : Compiled article where
  inputs := header
  rows := rows
  checked := FamilyMeaning.TwoReplies.checked
  header := by
    apply written_kind.mpr
    refine ⟨Block.read_iff.mpr ⟨?_,?_⟩,rfl⟩
    · intro i j h; contradiction
    · intro i; change Fin 1 at i; fin_cases i; rfl
  recovered := by
    intro i
    apply written_roundtrip
    · change Fin 2 at i; fin_cases i <;>
        simp [article,Inquiry.inquiry,rows,noted,survey,Row.fresh,Argument.fresh,Domain.raw,absent]
    · change Fin 2 at i
      fin_cases i <;> unfold Permitted <;> decide
    · change Fin 2 at i
      fin_cases i <;> rfl
  positions := by intro i; change Fin 2 at i; fin_cases i <;> rfl

theorem accepted : compile article = some chosen := complete chosen

noncomputable section

def indexAt (i : ℕ) := single.{0} i

def parameters {A : Type} (D : PresentedType A) : Base.{0} 1 :=
  .plain (fun _ => ⟨A,D⟩) Catalogue.finite

abbrev source := Rows.family.{0} chosen.rows

variable {A : Type} (D : PresentedType A)

abbrev Tree (n : ℕ) := chosen.Tree (parameters D) (indexAt n)

def first : Case article := ⟨0,by decide⟩
def second : Case article := ⟨1,by decide⟩

def noteShape (n : ℕ) (x : A) : source.Node (parameters D) (indexAt n) :=
  ⟨first,(⟨⟨n⟩,x,PUnit.unit⟩ : Σ _ : ULift.{0} ℕ, Σ _ : A, PUnit.{1}),rfl⟩

def surveyShape (k : ℕ) : source.Node (parameters D) (indexAt (k+1)) :=
  ⟨second,(⟨⟨k⟩,fun _ => ⟨PUnit.unit,PUnit.unit⟩,PUnit.unit⟩ : Σ _ : ULift.{0} ℕ, Σ _ : (ULift.{0} ℕ → Σ _ : PUnit.{1},PUnit.{1}), PUnit.{1}),rfl⟩

def position (k j : ℕ) (right : Bool) : source.polynomial.Position (surveyShape D k) :=
  let side : PUnit.{1} ⊕ PUnit.{1} := if right then .inr .unit else .inl .unit
  Sum.inr (Sum.inl (Sigma.mk (β := fun _ : ULift.{0} ℕ => PUnit.{1} ⊕ PUnit.{1}) ⟨j⟩ side))

theorem reply_indices (k j : ℕ) :
    source.polynomial.next (surveyShape D k) (position D k j false) = indexAt j ∧
    source.polynomial.next (surveyShape D k) (position D k j true) = indexAt k :=
  ⟨rfl,rfl⟩

def note (n : ℕ) (x : A) : Tree D n :=
  source.construct (noteShape D n x) PUnit.unit

def parts (k : ℕ) (l : ∀ j, Tree D j) (r : ℕ → Tree D k) : source.Parts (surveyShape D k) :=
  (PUnit.unit,(fun j : ULift.{0} ℕ => (ULift.up (l j.down),ULift.up (r j.down))),PUnit.unit)

def issue (k : ℕ) (l : ∀ j, Tree D j) (r : ℕ → Tree D k) : Tree D (k+1) :=
  source.construct (surveyShape D k) (parts D k l r)

open FamilyMeaning.TwoReplies (meaning SurveyData)

abbrev Input (b : Base.{0} 1) := (b.basic 0).carrier

def payload (b : Base.{0} 1) (t : Fin 2) :
    source.Data b t ≃ meaning.Data (Input b) t := by
  rcases t with ⟨_ | _ | t,h⟩
  · change (Σ _ : ULift.{0} ℕ, Σ _ : Input b, PUnit.{1}) ≃ ℕ × Input b
    exact ⟨fun ⟨i,x,_⟩ => (i.down,x),fun a => ⟨⟨a.1⟩,a.2,.unit⟩,
      fun _ => rfl,fun _ => rfl⟩
  · change (Σ _ : ULift.{0} ℕ, Σ _ : (ULift.{0} ℕ → Σ _ : PUnit.{1},PUnit.{1}), PUnit.{1}) ≃ SurveyData
    exact ⟨fun ⟨i,f,_⟩ => ⟨i.down,fun j => f ⟨j⟩,.unit⟩,
      fun ⟨i,f,_⟩ => ⟨⟨i⟩,fun j => f j.down,.unit⟩,fun _ => rfl, fun _ => rfl⟩
  · omega

def positions (b : Base.{0} 1) (t : Fin 2) (x : source.Data b t) :
    source.Places b t x ≃ meaning.Places (Input b) t (payload b t x) := by
  rcases t with ⟨_ | _ | t,h⟩
  · exact Equiv.refl PEmpty.{1}
  · exact Equiv.sumCongr (Equiv.refl PEmpty.{1})
      (Equiv.sumCongr (Equiv.sigmaCongr Equiv.ulift
        (fun _ => Equiv.refl (PUnit.{1} ⊕ PUnit.{1}))) (Equiv.refl PEmpty.{1}))
  · omega

def comparison : Field.Family.Comparison source meaning where
  context := Input
  index _ := single.symm
  data := payload
  result b t x := by
    change Fin 2 at t
    fin_cases t <;> rfl
  positions := positions
  child b t x j := by
    change Fin 2 at t
    fin_cases t
    · exact PEmpty.elim j
    · change PEmpty.{1} ⊕ (Σ _ : ULift.{0} ℕ, PUnit.{1} ⊕ PUnit.{1}) ⊕ PEmpty.{1} at j
      rcases j with h | (⟨j,l | r⟩ | h)
      · exact PEmpty.elim h
      · rfl
      · rfl
      · exact PEmpty.elim h

def transfer (n : ℕ) : Tree D n ≃ FamilyMeaning.TwoReplies.Tree A n :=
  comparison.trees (parameters D) (indexAt n)

open FamilyMeaning.TwoReplies (pairOf surveyNode run)

theorem note_preserved (n : ℕ) (x : A) :
    transfer D n (note D n x) = FamilyMeaning.TwoReplies.note n x := by
  obtain ⟨ys,h,_⟩ := comparison.construct (noteShape D n x) PUnit.unit
  refine h.trans ?_
  unfold FamilyMeaning.TwoReplies.note Field.Family.construct
  congr 1
  funext j
  exact PEmpty.elim j

set_option maxHeartbeats 500000 in
theorem survey_preserved (k : ℕ) (l : ∀ j, Tree D j) (r : ℕ → Tree D k) :
    transfer D (k+1) (issue D k l r) =
      FamilyMeaning.TwoReplies.issue k (fun j => transfer D j (l j))
        (fun j => transfer D k (r j)) := by
  obtain ⟨ys,h,preserve⟩ := comparison.construct (surveyShape D k) (parts D k l r)
  refine h.trans ?_
  unfold FamilyMeaning.TwoReplies.issue Field.Family.construct
  congr 1
  funext j
  change PEmpty.{1} ⊕ (Σ _ : ℕ, PUnit.{1} ⊕ PUnit.{1}) ⊕ PEmpty.{1} at j
  rcases j with h | (⟨j,l | r⟩ | h)
  · exact PEmpty.elim h
  · exact preserve (position D k j false)
  · exact preserve (position D k j true)
  · exact PEmpty.elim h

/-- The semantic output of the compiled tree, with the old client
allowed to choose its own inspection order. -/
def interpret (n : ℕ) (x : Tree D n) : A × Inquiry.Identity n n := run A n (transfer D n x)

theorem inspection (s : InquiryDemand.Strategy) (n : ℕ) (x : Tree D n) :
    interpret D n x =
      (InquiryDemand.inspectWith s).algebra.initialSection.toFun A n (transfer D n x) :=
  by rw [InquiryDemand.agrees]; rfl

theorem observed (k : ℕ) :
    let data := MaterialInquiry.numbers
    interpret data (k+1)
      (issue data k (fun j => note data j j) (fun _ => note data k 0)) =
        (k+1,Inquiry.Identity.here) := by
  dsimp only [interpret]
  erw [survey_preserved,FamilyMeaning.TwoReplies.survey_value]
  exact (congrArg (fun t => (run ℕ (k+1) t : ℕ × Inquiry.Identity (k+1) (k+1)))
    (note_preserved MaterialInquiry.numbers (k+1) (k+1))).trans
      (FamilyMeaning.TwoReplies.note_value (k+1) (k+1))

theorem same_horizon (k : ℕ) :
    let data := MaterialInquiry.numbers
    let x := note data k 0
    let y := note data k 1
    let m := chosen.model (parameters data) (indexAt k)
    m.value x ≠ m.value y ∧
      m.value x ∈ m.carrier ∧
      m.value x ∉ (chosen.model (parameters data) (indexAt (k+1))).carrier := by
  intro data x y m
  refine ⟨fun h => ?_,m.value_mem _,fun h => ?_⟩
  · have eq := congrArg (interpret data k) (m.value_injective h)
    dsimp only [x,y,interpret] at eq
    erw [note_preserved data k 0,note_preserved data k 1,
      FamilyMeaning.TwoReplies.note_value,FamilyMeaning.TwoReplies.note_value] at eq
    exact Nat.noConfusion (congrArg Prod.fst eq)
  · have eq := (chosen.membership x (indexAt (k+1))).mp h
    exact Nat.ne_of_lt (Nat.lt_succ_self k) (single.{0}.injective eq)

end

end Mettapedia.Languages.MeTTa.Relay.MaterialReadout
