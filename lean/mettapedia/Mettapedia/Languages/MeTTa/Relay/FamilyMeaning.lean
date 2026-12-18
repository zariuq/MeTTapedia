module

public import Mettapedia.Languages.MeTTa.Relay.Inquiry
public import Mettapedia.Languages.MeTTa.Relay.InductionArticle
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyPolynomial

/-!
# Interpreting the fields of a checked family

The constructor code supplies the number of cases and their recursive
paths. An interpretation supplies the ordinary payloads and the meaning
of the indices. These are semantic inputs: the structural path check
alone does not determine the meaning of arbitrary earlier declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.FamilyMeaning

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily.Paths InductionArticle

universe u v

abbrev Case (d : Article) := Fin d.constructors.length
def plan (d : Article) (i : Case d) := Shape.group d.constructors[i].printed

abbrev Interpretation {Base : Type v} (d : Article) (Index : Base → Type u) :=
  Field.Family Index (Case d) (plan d)

theorem readout {d : Article} (ok : verify d = true) :
    ∃ width, arity d.kind = some width ∧ ∀ i : Case d,
      fields d.name width d.params d.constructors[i].body =
        some (List.replicate d.params .data ++ d.constructors[i].printed) := by
  obtain ⟨width,h,_,_,_,row⟩ := (verify_iff _).mp ok
  exact ⟨width,h,fun i => (fields_iff ..).mpr (row _ (List.getElem_mem ..)).2⟩

namespace TwoReplies

open Inquiry

def article : Article :=
  ⟨inquiry,1,.pi (.head 0) (.pi (.const nat) (.head 0)),
    [⟨`noted,noted,[.data,.data]⟩,⟨`survey,survey,[.data,pairPlan]⟩]⟩

theorem checked : verify article = true := by
  simp [verify, article, arity, absent, checkRow,
    agrees, noted, survey, inquiry, nat, succ, replies, call, uniform, fields, scan,
    terminal, full, spine, Shape.join, Shape.pointwise, pairPlan,
    show (3 : Fin 4).val = 3 from rfl]

abbrev U := PUnit.{1}
abbrev SurveyData := Σ _ : ℕ, (Σ _ : ((j : ℕ) → Σ _ : U, U), U)

def Payload (A : Type) : Case article → Type
  | ⟨0,_⟩ => ℕ × A
  | ⟨1,_⟩ => SurveyData

def field (A : Type) : (i : Case article) →
    Field.Description ℕ (plan article i) (Payload A i)
  | ⟨0,_⟩ => .data (ℕ × A)
  | ⟨1,_⟩ => .split (.data ℕ) fun k =>
      .split (.each (fun j => .split (.child j) (fun _ => .child k))) (fun _ => .data U)

def horizon (A : Type) : (i : Case article) → Payload A i → ℕ
  | ⟨0,_⟩, pair => pair.1
  | ⟨1,_⟩, data => data.1 + 1

def meaning : Interpretation article (fun _ : Type => ℕ) :=
  ⟨Payload,field,horizon⟩

abbrev Tree := meaning.polynomial.Fix

def surveyData (k : ℕ) : SurveyData :=
  ⟨k,fun _ => ⟨PUnit.unit,PUnit.unit⟩,PUnit.unit⟩

def surveyNode (A : Type) (k : ℕ) : meaning.Node A (k+1) :=
  ⟨⟨1,by decide⟩,surveyData k,rfl⟩

def answer (A : Type) (n : ℕ) (_ : Tree A n) := A × Identity n n

/-- No coordinate map is supplied. The function, two results and
their distinct horizon types are recovered from the field description. -/
def method : meaning.Method answer
  | _,_,⟨⟨0,_⟩,(j,a),rfl⟩,_,_ => (a,.here)
  | A,_,⟨⟨1,_⟩,⟨k,f,_⟩,rfl⟩,_,ih => by
    have eq : f = (fun _ => ⟨PUnit.unit,PUnit.unit⟩) := by
      funext j
      cases f j with
      | mk u v => cases u; cases v; rfl
    subst f
    let atK := ih (k+1)
    change ULift (A × Identity (k+1) (k+1)) × ULift (A × Identity k k) at atK
    exact atK.1.down

noncomputable def run := meaning.evaluate answer method

def note {A : Type} (j : ℕ) (x : A) : Tree A j :=
  meaning.construct (⟨⟨0,by decide⟩,(j,x),rfl⟩ : meaning.Node A j) (by
    simp only [Field.Family.Parts,meaning,field,Field.Children]
    exact PUnit.unit)

def pairOf {A : Type} (k : ℕ) (left : ∀ j, Tree A j) (right : ℕ → Tree A k) :
    meaning.Parts (surveyNode A k) :=
  ⟨PUnit.unit,(fun j => (ULift.up (left j),ULift.up (right j))),PUnit.unit⟩

def issue {A : Type} (k : ℕ) (left : ∀ j, Tree A j) (right : ℕ → Tree A k) : Tree A (k+1) :=
  meaning.construct (surveyNode A k) (pairOf k left right)

theorem note_value {A : Type} (j : ℕ) (x : A) :
    run A j (note j x) = (x,Identity.here) := by
  unfold run note
  erw [Field.Family.compute]
  rfl

theorem survey_value {A : Type} (k : ℕ) (left : ∀ j, Tree A j) (right : ℕ → Tree A k) :
    run A (k+1) (issue k left right) = run A (k+1) (left (k+1)) := by
  unfold run issue
  erw [Field.Family.compute]

theorem observed (k : ℕ) :
    run ℕ (k+1) (issue k (fun j => note j j) (fun _ => note k 0)) = (k+1,Identity.here) := by
  rw [survey_value,note_value]

theorem same_index_separation (k : ℕ) :
    let s := surveyNode ℕ k
    let a := pairOf k (fun j => note j 0) (fun _ => note k 1)
    let l : meaning.polynomial.Position s := .inr (.inl ⟨k,.inl PUnit.unit⟩)
    let r : meaning.polynomial.Position s := .inr (.inl ⟨k,.inr PUnit.unit⟩)
    meaning.polynomial.next s l = meaning.polynomial.next s r ∧
    (run ℕ _ (meaning.order s a l)).1 ≠ (run ℕ _ (meaning.order s a r)).1 := by
  refine ⟨rfl,?_⟩
  change (run ℕ k (note k 0)).1 ≠ (run ℕ k (note k 1)).1
  simp [note_value]

end TwoReplies

end Mettapedia.Languages.MeTTa.Relay.FamilyMeaning
