module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyBundles

/-!
# An inquiry with two indexed replies at every requested horizon

A note carries one sample at a declared horizon. A survey at k+1
offers, for every request j, inquiries at j and at k. The methods
may use the first reply's evidence at horizon k+1 only by asking
at that horizon or transporting the evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Inquiry

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily.Paths

def inquiry := Lean.Name.mkSimple "Inquiry"
def nat := Lean.Name.mkSimple "Nat"
def succ := Lean.Name.mkSimple "succ"

abbrev call {n : ℕ} (a i : Tm ℕ n) := Tm.app (.app (.const inquiry) a) i

def replies : Tm ℕ 2 :=
  .pi (.const nat) (.sigma (call (.var 2) (.var 0)) (call (.var 3) (.var 2)))

def survey : Tm ℕ 0 :=
  .pi (.head 0) (.pi (.const nat)
    (.pi replies (call (.var 2) (.app (.const succ) (.var 1)))))

def noted : Tm ℕ 0 :=
  .pi (.head 0) (.pi (.const nat) (.pi (.var 1) (call (.var 2) (.var 1))))

abbrev pairPlan := Shape.each (.split .child .child)

theorem survey_fields :
    fields inquiry 2 1 survey = some [.data,.data,pairPlan] := by
  simp [inquiry,nat,succ,survey,replies,fields,scan,terminal,full,spine,absent,uniform,pairPlan,Shape.join,Shape.pointwise,show (3 : Fin 4).val = 3 from rfl]

theorem note_fields :
    fields inquiry 2 1 noted = some [.data,.data,.data] := by
  simp [inquiry,nat,noted,fields,scan,terminal,full,spine,absent,uniform]

theorem admissible_path :
    Nonempty (Declaration.IndexedFamily.ConstructorType inquiry 2 survey) :=
  constructor_positive _ _ _ survey_fields

def changeParameter : Tm ℕ 2 :=
  .pi (.const nat) (.sigma (call (.var 2) (.var 0)) (call (.var 2) (.var 2)))

theorem shadowing : scan inquiry 2 1 changeParameter = none := by
  simp [inquiry,nat,changeParameter,scan,terminal,full,spine,absent,uniform,Shape.join]

def negative : Tm ℕ 2 :=
  .sigma (.const nat) (.pi (call (.var 2) (.var 0)) (.const nat))

theorem negative_hidden : scan inquiry 2 1 negative = none := by
  simp [inquiry,nat,negative,scan,terminal,absent,Shape.join]

inductive Entry (A : Type) : ℕ → Type where
  | noted (k : ℕ) (value : A) : Entry A k
  | survey (k : ℕ) : Entry A (k+1)

def Slot {A : Type} : {k : ℕ} → Entry A k → Type
  | _, .noted _ _ => Empty
  | _, .survey _ => ℕ × Bool

abbrev scheme : IndexedPolynomial Type (fun _ => ℕ) where
  Shape := Entry
  Position := Slot
  next := fun {_ _} s => match s with
    | .noted _ _ => Empty.elim
    | .survey k => fun (requested,side) => if side then k else requested

def path : {A : Type} → {i : ℕ} → Entry A i → Shape
  | _,_,.noted _ _ => .data
  | _,_,.survey _ => pairPlan

def layout : {A : Type} → {i : ℕ} → (s : Entry A i) → Layout.{0} (path s)
  | _,_,.noted _ _ => .data
  | _,_,.survey _ => .each ℕ fun _ => .split .child .child

def branches : (Σ _ : ℕ, PUnit ⊕ PUnit) ≃ ℕ × Bool where
  toFun
    | ⟨j,.inl _⟩ => (j,false)
    | ⟨j,.inr _⟩ => (j,true)
  invFun
    | (j,false) => ⟨j,.inl PUnit.unit⟩
    | (j,true) => ⟨j,.inr PUnit.unit⟩
  left_inv := by rintro ⟨_,_ | _⟩ <;> rfl
  right_inv := by rintro ⟨_,_ | _⟩ <;> rfl

def coordinates : {A : Type} → {i : ℕ} → (s : Entry A i) → (layout s).Pos ≃ Slot s
  | _,_,.noted _ _ => ⟨PEmpty.elim,Empty.elim,fun i => PEmpty.elim i,fun j => Empty.elim j⟩
  | _,_,.survey _ => branches

def view : Addressing scheme := ⟨path,layout,coordinates⟩

/-- A type-valued interpretation of the one constructor of Nat identity. -/
inductive Identity (n : ℕ) : ℕ → Type where
  | here : Identity n n

def Answer (A : Type) (n : ℕ) (_ : scheme.Fix A n) := A × Identity n n

def ask : view.Method Answer
  | _,_,.noted _ a,_,_ => (a,.here)
  | A,_,.survey k,children,ih =>
    let atRequest := (view.args (Entry.survey (A := A) k)
      (fun slot => Answer A (scheme.next (Entry.survey k) slot) (children slot))).symm ih
    atRequest (k+1,false)

noncomputable def evaluate :=
  (view.displayed Answer ask).initialSection.toFun

def leaf {A : Type} (k : ℕ) (x : A) : scheme.Fix A k :=
  .roll (Entry.noted k x) (fun i => Empty.elim i)

def twin {A : Type} (k : ℕ) (l : ∀ j, scheme.Fix A j)
    (r : ℕ → scheme.Fix A k) : scheme.Fix A (k+1) :=
  .roll (Entry.survey k) (fun (j,which) => match which with
    | false => l j
    | true => r j)

theorem note_value {A : Type} (k : ℕ) (a : A) :
    evaluate A k (leaf k a) = (a,Identity.here) := rfl

theorem survey_value {A : Type} (k : ℕ) (l : ∀ j, scheme.Fix A j)
    (r : ℕ → scheme.Fix A k) :
    evaluate A (k+1) (twin k l r) = evaluate A (k+1) (l (k+1)) := by
  unfold evaluate twin
  rw [IndexedPolynomial.Algebra.Displayed.initialSection_roll]
  simp only [Addressing.displayed, ask, Equiv.symm_apply_apply]
  rfl

def exampleAt (k : ℕ) :=
  twin k (fun j => leaf j j) (fun _ => leaf k 0)

theorem survey_answer (k : ℕ) :
    evaluate ℕ (k+1) (exampleAt k) = (k+1,Identity.here) := by
  rw [exampleAt, survey_value, note_value]

theorem different_same_horizon (k : ℕ) :
    let s := Entry.survey (A := ℕ) k
    scheme.next s (k,false) = scheme.next s (k,true) ∧
      (view.address s).symm (k,false) ≠ (view.address s).symm (k,true) := by
  intro s
  refine ⟨rfl,fun equal => ?_⟩
  have wrong : (k,false) = (k,true) := (view.address s).symm.injective equal
  simp at wrong

theorem cannot_forget_side :
    ¬ Function.Bijective (fun answers : ℕ → Bool =>
      answers ∘ (Prod.fst : ℕ × Bool → ℕ)) := by
  rw [preserves_iff]
  intro bij
  have h : ((0:ℕ),false) = (0,true) := bij.1 rfl
  contradiction

end Mettapedia.Languages.MeTTa.Relay.Inquiry
