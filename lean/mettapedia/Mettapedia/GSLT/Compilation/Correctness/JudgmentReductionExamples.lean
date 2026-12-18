module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentRealization
public meta import Mettapedia.GSLT.Compilation.Correctness.JudgmentRealization

/-!
# Parallel witnesses and a new equality

Two occurrences of the same inference each cite two hypotheses.
Both allow the move from λy.x to λy.y in context x. An equation makes
a third term a representative of λy.x. Declaring this equation as a
conversion preserves every earlier move and enables a new one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Examples

open _root_.CategoryTheory
open ContextualPresentation
open Mettapedia.OSLF.Binding (Signature Term Ctx)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment signature)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Hosting.Premises (ContextualInference)
open PresentationSearch (Code)

inductive Head where | allow | reduce | convert deriving DecidableEq

abbrev S : Signature := ⟨Unit,fun _ => Bool,fun op => if op then [([()],())] else []⟩
abbrev arities : Head → List (Ctx S × S.Srt) := fun _ => [([],()),([],())]
abbrev scope : Ctx S := [()]
abbrev frame : Frame S := ⟨Empty, Empty.elim⟩
abbrev Expression := Term (signature S frame.arity) scope ()

def outer : Expression := .op (.inl true) (.cons (.var (.succ .zero)) .nil)
def inner : Expression := .op (.inl true) (.cons (.var .zero) .nil)
def marker : Expression := .op (.inl false) .nil

def claim (h : Head) (x y : Expression) : Judgment arities frame :=
  ⟨h,scope,.cons x (.cons y .nil)⟩

def rule : ContextualInference (S := S) arities :=
  ⟨frame,[claim .allow outer inner, claim .allow outer inner],claim .reduce outer inner⟩

def language : Presentation (S := S) arities := ⟨Bool,fun _ => rule⟩
abbrev A := ofTheory language frame
def Γ : List A.Fact := [claim .allow outer inner, claim .allow outer inner, claim .convert marker outer]
def R : JudgmentReduction := ⟨A,scope,(), Γ, [⟨.convert,rfl⟩], [⟨.reduce,rfl⟩]⟩

def choice (i : Bool) : PresentationSearch.Choice A.rules A.frame :=
  ⟨i,fun v => Empty.elim v⟩

def plan : Enumeration A where
  read
    | 0 => some (choice false)
    | 1 => some (choice true)
    | _ => none
  covers := by
    rintro ⟨i,σ⟩
    have same : σ = (choice i).values := funext fun v => Empty.elim v
    subst σ
    cases i
    · exact ⟨0,choice false,rfl,rfl,rfl,rfl⟩
    · exact ⟨1,choice true,rfl,rfl,rfl,rfl⟩
  equality := by
    letI : DecidableEq frame.Names := inferInstanceAs (DecidableEq Empty)
    exact PresentationSearch.judgmentEq (S := S) arities frame

def wire (site : Nat) (parents : List Nat) : Code :=
  (2,[(0,[]),(1,[]),(site,parents)])

def eqProof : Code := (0,[(2,[])])

def event (site : Nat) (parents : List Nat) : R.Occurrence Code marker inner :=
  ⟨outer,inner,@Conversion.apply R Code marker outer ⟨0,by decide⟩ eqProof,⟨0,by decide⟩,
    wire site parents,@Conversion.same R Code inner inner⟩

set_option maxHeartbeats 600000 in
theorem controls :
    plan.check Γ (claim .convert marker outer) eqProof = true ∧
    plan.check Γ (claim .reduce outer inner) (wire 3 [0,1]) = true ∧
    plan.check Γ (claim .reduce outer inner) (wire 4 [0,1]) = true ∧
    plan.check Γ (claim .reduce outer inner) (wire 3 [1,0]) = true ∧
    plan.check Γ (claim .reduce outer inner) (wire 3 [0,0]) = true ∧
    plan.check Γ (claim .reduce inner inner) (wire 3 [0,1]) = false ∧
    plan.check Γ (claim .reduce outer inner) (wire 3 [0,2]) = false ∧
    plan.check Γ (claim .reduce outer inner) (wire 3 [0]) = false ∧
    plan.check Γ (claim .reduce outer inner) (wire 5 [0,1]) = false := by
  decide +kernel

abbrev certified := {p : R.Occurrence Code marker inner // R.accepted (R.graph plan) p}

def evidence (site : Nat) (refs : List Nat)
    (ok : plan.check Γ (claim .reduce outer inner) (wire site refs) = true) : certified :=
  ⟨event site refs,controls.1,ok,rfl⟩

def first := evidence 3 [0,1] controls.2.1
def second := evidence 4 [0,1] controls.2.2.1
def reverse := evidence 3 [1,0] controls.2.2.2.1
def repeated := evidence 3 [0,0] controls.2.2.2.2.1

abbrev run := (R.proofGraphs plan).evidenceEquiv marker inner

theorem parallel :
    run first ≠ run second ∧ run first ≠ run reverse ∧ run first ≠ run repeated := by
  refine ⟨?_,?_,?_⟩ <;> intro eq <;>
    have h := congrArg (fun p : certified => p.val.label) (run.injective eq) <;> cases h

theorem enabled : R.program.Step marker inner :=
  (R.observable (R.executes plan) R.answer (R.executions plan)).steps.erase (run first)

def bare : JudgmentReduction := { R with equations := [] }

def includeEq : bare ⟶ R where
  hom := 𝟙 _
  context := Mettapedia.OSLF.Binding.mapSorts_id _
  sort := rfl
  assumptions := (Translation.id R).assumptions
  laws := by intro c mem; cases mem
  transitions := (Translation.id R).transitions

theorem no_conversions {x y : bare.State} (h : bare.source.Equiv x y) : x = y := by
  change bare.converts bare.sourceProof x y at h
  induction h with
  | rel _ _ p => exact Fin.elim0 p.choose
  | refl _ => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem blocked : ¬ bare.source.IsRedex marker := by
  rintro ⟨y,a,b,before,⟨idx,d⟩,after⟩
  have bind : marker = a := no_conversions before
  subst a
  obtain ⟨idx,hidx⟩ := idx
  change idx < 1 at hidx
  obtain rfl : idx = 0 := by omega
  have excludes : ∀ q : A.stage.source.Judgment,
      A.stage.source.Derives (· ∈ Open.inputs A Γ) q →
      q ≠ (claim .reduce marker b,()) := by
    intro q pr
    cases pr with
    | hyp mem =>
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
      simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl <;> intro eq <;> cases eq
    | infer enabled _ =>
      obtain ⟨r,_⟩ := enabled
      let hit : A.rules.Instance (Open.label A) q.1 q.2 := r
      intro eq
      subst q
      obtain ⟨site,_,_,given,_⟩ := hit
      cases site <;> cases given
  exact excludes _ d rfl

theorem fails_cover :
    ¬ Nonempty (Ultrainfinite.StepCover bare.source R.source includeEq.action.mapTerm) := by
  rintro ⟨cov⟩
  have step : R.source.Step (includeEq.action.mapTerm marker) inner := by
    change R.source.Step ((Translation.id R).value marker) inner
    rw [show (Translation.id R).value marker = marker from Translation.identity_term R _]
    exact (R.step_iff _ _).mp enabled
  obtain ⟨t,h,_⟩ := cov.liftStep step
  exact blocked ⟨t,h⟩

#print axioms parallel
#print axioms fails_cover

#print axioms controls

end Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Examples
