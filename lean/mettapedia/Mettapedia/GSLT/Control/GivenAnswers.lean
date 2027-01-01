module

public import Mettapedia.GSLT.Control.StrategyRoles
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand

/-!
# What a Given declaration tells the search procedure

Each declared port is either supplied by the question or filled by the
answer. A position belongs to just one side. Consequently, a projection
to answers can retain all derivable rows, in order, even when proofs
are repeated. A first-answer request may then truncate this same list.
The guarantee uses the coverage of the underlying derivation stream.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.GivenAnswers

open AuthoredEvaluation AuthoredEvaluation.Named FairOccurrenceEnumeration
open Mettapedia.OSLF.MeTTaIL.Syntax

def validFor (g : Given) (j : JudgmentDecl) : Bool :=
  g.judgment == j.head && g.fields.length == j.arity

theorem valid_iff (g : Given) (j : JudgmentDecl) :
    validFor g j ↔ g.judgment = j.head ∧ g.fields.length = j.arity := by
  simp [validFor]

/-- A plan fixes the positions, including noncontiguous input ports. -/
def givenAt (g : Given) (i : Fin g.fields.length) := g.fields[i].isSome

variable (g : Given) (Ty : Fin g.fields.length → Type*)

abbrev Row := ∀ i, Ty i
abbrev Inputs := ∀ i : {i // givenAt g i}, Ty i.val
abbrev Outputs := ∀ i : {i // ¬givenAt g i}, Ty i.val

def inputs (r : Row g Ty) : Inputs g Ty := fun i => r i.val
def outputs (r : Row g Ty) : Outputs g Ty := fun i => r i.val

def fill (x : Inputs g Ty) (y : Outputs g Ty) : Row g Ty :=
  fun i => if h : givenAt g i then x ⟨i,h⟩ else y ⟨i,h⟩

@[simp] theorem inputs_fill (x : Inputs g Ty) (y : Outputs g Ty) :
    inputs g Ty (fill g Ty x y) = x := by
  funext i
  simp [inputs,fill,i.property]

@[simp] theorem outputs_fill (x : Inputs g Ty) (y : Outputs g Ty) :
    outputs g Ty (fill g Ty x y) = y := by
  funext i
  simp [outputs,fill,i.property]

@[simp] theorem fill_row (r : Row g Ty) :
    fill g Ty (inputs g Ty r) (outputs g Ty r) = r := by
  funext i
  by_cases h : givenAt g i <;> simp [fill,h,inputs,outputs]

def split : Row g Ty ≃ Inputs g Ty × Outputs g Ty where
  toFun r := (inputs g Ty r,outputs g Ty r)
  invFun v := fill g Ty v.1 v.2
  left_inv := fill_row g Ty
  right_inv := by intro v; simp

variable [DecidableEq (Inputs g Ty)]

def rowsAt (rows : List (Row g Ty)) (x : Inputs g Ty) :=
  rows.filter (fun r => decide (inputs g Ty r = x))

def answers (rows : List (Row g Ty)) (x : Inputs g Ty) :=
  (rowsAt g Ty rows x).map (outputs g Ty)

theorem read_back (rows : List (Row g Ty)) (x : Inputs g Ty) :
    (answers g Ty rows x).map (fill g Ty x) = rowsAt g Ty rows x := by
  rw [answers,List.map_map]
  conv => rhs; rw [← List.map_id (rowsAt g Ty rows x)]
  apply List.map_congr_left
  intro r mem
  have eq := of_decide_eq_true (List.mem_filter.mp mem).2
  change fill g Ty x (outputs g Ty r) = r
  rw [← eq,fill_row]

theorem declared_answer_iff {derivable : Row g Ty → Prop}
    (rows : List (Row g Ty)) (listed : ∀ r, r ∈ rows ↔ derivable r)
    (x : Inputs g Ty) (y : Outputs g Ty) :
    y ∈ answers g Ty rows x ↔ derivable (fill g Ty x y) := by
  rw [← listed]
  constructor
  · intro h
    have mem := List.mem_map_of_mem (f := fill g Ty x) h
    rw [read_back] at mem
    exact (List.mem_filter.mp mem).1
  · intro h
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,by simp⟩,outputs_fill g Ty x y⟩

theorem demand (rows : List (Row g Ty)) (x : Inputs g Ty)
    (request : AnswerDemand) (status : Status) :
    let a := request.observe (answers g Ty rows x) status
    let r := request.observe (rowsAt g Ty rows x) status
    a.answers.map (fill g Ty x) = r.answers ∧ a.status = r.status := by
  cases request with
  | all => exact ⟨read_back g Ty rows x,rfl⟩
  | take n =>
    constructor
    · simp only [AnswerDemand.observe_take_answers,List.map_take,read_back]
    · have length : (answers g Ty rows x).length = (rowsAt g Ty rows x).length :=
        List.length_map (outputs g Ty)
      simp only [AnswerDemand.observe,length]
      split <;> rfl

/-- A named row overrides a fallback. Only explicit answer demands are
interpreted here. Allowances govern scheduling at inference sites. -/
def wanted (p : QuestionPlan) (head : String) : Option AnswerDemand :=
  match (p.rows.lookup (some head)).or (p.rows.lookup none) with
  | none | some [.word "all"] => some .all
  | some [.word "first"] => some .first
  | _ => none

end Mettapedia.GSLT.Control.GivenAnswers
