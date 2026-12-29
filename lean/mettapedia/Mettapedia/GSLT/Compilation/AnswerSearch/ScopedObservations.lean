module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedProjection
public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedControls

/-!
# Positive and negative controls for scoped observations

The outer variable has a base type. A fresh variable is given one
alternative type and two identical base type declarations. The outer
declaration is retained but moved out by one level. A fourth, dependent
type mentions the fresh variable itself. A bare output unknown is not
allowed to carry that variable out of its scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Controls.Observation

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Hosting.Premises.ModedInferences
open Hosting.Premises.ModedInferences.Examples
open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

def lit (o : Op) : Term (Op ⊕ Name) := .node (.inl o) .nil
def arg : Term (Op ⊕ Name) := .node (.inr .A) .nil
def declare (t : Term (Op ⊕ Name)) : Hypothesis (Term (Op ⊕ Name)) :=
  ⟨⟨.idx 0,t⟩,0⟩

def localPremise : Premise Op Name where
  binders := [lit .base]
  hypotheses := [declare (.idx 0),declare (lit .one),declare (lit .base),declare (lit .base)]
  judgment := ⟨.idx 0,arg⟩

def checkType : Pattern Op Name where
  ask := localPremise
  fixedNames := [.A]
  result := arg
  determinedOutput := by decide
  determinedResult := by decide

def inferType : Pattern Op Name where
  ask := localPremise
  fixedNames := []
  result := arg
  determinedOutput := by decide
  determinedResult := by decide

def check (o : Op) := checkType.view (fun _ => point o) (localQuestion [localType])
def inferLocal := inferType.view (fun _ => point .zero) (localQuestion [localType])
def plain := language.equations tests
def answers := Projection.extend plain

theorem extended_context :
    inferLocal.question.context = [point .base,point .base] ∧
    (inferLocal.question.hypotheses.map (·.input)) =
      [.idx 0,.idx 0,.idx 0,.idx 0,.idx 1] :=
  ⟨rfl,rfl⟩

theorem lexical_export :
    inferLocal.select (.idx 0) = none ∧
    inferLocal.select (point .one) = some (point .one) ∧
    (check .base).select (point .one) = none := ⟨rfl,rfl,rfl⟩

private def raw : List (Term Op) := [Term.idx 0,point .one,point .base,point .base]

private theorem raw_complete :
    plain.runs .written inferLocal.question (.done raw) :=
  (end_iff ..).mpr ⟨1,rfl⟩

private theorem fixed_complete (o : Op) :
    plain.runs .written (check o).question (.done raw) := raw_complete

theorem collected_twice :
    answers.Returns .written (.inr (check .base)) {point .base,point .base} := by
  apply (Projection.returns ..).mpr
  exact ⟨_,⟨_,fixed_complete .base,rfl⟩,rfl⟩

theorem inner_shadows :
    answers.Returns .written (.inr inferLocal) {point .one,point .base,point .base} := by
  apply (Projection.returns ..).mpr
  exact ⟨_,⟨_,raw_complete,rfl⟩,rfl⟩

/-- Only the first successful pattern match may decide the winner. -/
theorem first_fitting :
    Search.once (answers.runs .written (.inr (check .base))) (.done [point .base]) ∧
    Search.once (answers.runs .written (.inr inferLocal)) (.done [point .one]) := by
  exact ⟨(Projection.first _ _ (fixed_complete .base)).mpr rfl,
    (Projection.first _ _ raw_complete).mpr rfl⟩

theorem absent_other :
    answers.Returns .written (.inr (check .zero)) 0 ∧
    (Condition.absent localPremise [.A] (Hosting.Premises.ModedInferences.Derives typing language.supplies)).holds
      (localQuestion [localType]) (fun _ => point .zero) := by
  have empty : answers.Returns .written (.inr (check .zero)) 0 :=
    (Projection.returns ..).mpr ⟨_,⟨_,fixed_complete .zero,rfl⟩,rfl⟩
  exact ⟨empty,(checkType.observed _ _ language tests typing_wellModed empty).1.mp rfl⟩

theorem present_base :
    ¬ (Condition.absent localPremise [.A] (Hosting.Premises.ModedInferences.Derives typing language.supplies)).holds
      (localQuestion [localType]) (fun _ => point .base) := by
  intro hit
  have empty := (checkType.observed _ _ language tests typing_wellModed collected_twice).1.mpr hit
  simp at empty

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Controls.Observation
