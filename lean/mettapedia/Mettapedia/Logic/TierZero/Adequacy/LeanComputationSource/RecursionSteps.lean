module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursionDerivations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Inverting an opening of a recursor

Parameter, former and restored-former cases ask different questions.
All three bind one expression, sharing the domain between the two
endpoints and the type of the equation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace RecursionSteps

open Elimination (under block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open AppliedFamily (field)
open UnseenValues (head sortAt)
open InductiveAdmission (goal)
open ContainerInstance (shift substitute)
open ConstructorLookup (pos first following)
open RecursionInputs (ask)
open RecursionInstances (withMotive withFamily real symbolic supply)
open RecursionDerivations (recovers_iff Clear)
open MethodInstances (supplied)
open EquationSteps (wrap)
open FieldIndices.Scope (position)
open Mettapedia.Languages.Lean
open Spec.RecursorQuestions (Request)
open MethodTargets (code)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

noncomputable section

def parameter (ctx : MethodSteps.State B Γ) : MethodSteps.State B (expr :: Γ) :=
  {ctx.enter with params := supplied ctx.params}

abbrev question (ctx : MethodSteps.State B Γ) (m : T B Γ level) (k : T B Γ pos)
    (b : T B (head :: Γ) block) (d : T B Γ block) (g : T B Γ goal)
    (out : EquationSteps.Equation B Γ) :=
  ask ctx.owner m k ctx.flag ctx.params ctx.recursors b d g out.left out.right out.type

end

theorem code_parameter (ctx : MethodSteps.State B Γ) (r : Request) :
    under (code ctx r) = code (parameter ctx) r := by
  rw [MethodTargets.code_enter]
  cases r <;> rfl

def Introduces (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (ctx : MethodSteps.State B Γ) (m : T B Γ level) (k : T B Γ pos)
    (t w : T B Γ expr) (b : T B (head :: expr :: Γ) block) (d : T B (expr :: Γ) block)
    (g : T B Γ goal) (localFacts : Facts Judged B (expr :: Γ))
    (out : EquationSteps.Equation B Γ) : Prop :=
  ∃ a inner, out = wrap a inner ∧
    From A ⟨Γ,hs,MotiveTelescope.ask t w w (sortAt noSorts (under m)) a⟩ ∧
    From A ⟨expr :: Γ,localFacts,
      question ctx.enter (under m) (following (under k))
        (supply b ctx.params k) (under (substitute d w)) (under g) inner⟩

variable [DecidableEq V] (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
  (ctx : MethodSteps.State B Γ) (m : T B Γ level) (k : T B Γ pos)
include clean quiet

theorem at_methods (b : T B (head :: Γ) seqTy) (d : T B Γ seqTy)
    (g : T B Γ goal) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx m k (whereAt noSorts b) (whereAt noSorts d) g out⟩ ↔
      From A ⟨Γ,hs,MethodSteps.question ctx first first b d g out⟩ := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | methods _ _ _ _ _ _ _ _ _ _ _ _ sub => exact sub
  · exact .methods _ _ _ _ _ _ _ _ _ _ _ _

theorem at_parameter (t : T B Γ expr) (b : T B (head :: expr :: Γ) block)
    (d : T B (expr :: Γ) block) (g : T B Γ goal) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx m first (paramAt noSorts (shift head t) (swapFirst b))
      (paramAt noSorts t d) g out⟩ ↔
      ∃ inner, out = wrap t inner ∧ From A ⟨expr :: Γ,FamilyFormation.below expr hs,
        question (parameter ctx) (under m) first b d (under g) inner⟩ := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    generalize moved : shift head t = _a at step
    generalize body : swapFirst b = f at step
    cases step with
    | parameter _ _ _ _ _ _ _ _ _ l v y sub =>
      have same := congrArg swapFirst body
      rw [swap_twice,swap_twice] at same
      cases same
      exact ⟨⟨l,v,y⟩,rfl,sub⟩
  · rintro ⟨⟨l,v,y⟩,eq,more⟩
    cases eq
    exact .parameter _ _ _ _ _ _ _ _ _ _ _ _ more

theorem at_member (t : T B Γ expr) (b : T B (head :: expr :: Γ) block)
    (d : T B (expr :: Γ) block) (g : T B Γ goal) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx m k (formerAt noSorts (shift head t) (swapFirst b))
      (formerAt noSorts t d) g out⟩ ↔
      Introduces A hs ctx m k t (real ctx.owner k ctx.params) b d g
        (withFamily hs ctx.owner k ctx.params t) out := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    generalize moved : shift head t = _a at step
    generalize body : swapFirst b = f at step
    cases step with
    | member _ _ _ _ _ _ _ a _ _ _ l v y mot sub =>
      have same := congrArg swapFirst body
      rw [swap_twice,swap_twice] at same
      cases same
      exact ⟨a,⟨l,v,y⟩,rfl,mot,sub⟩
  · rintro ⟨a,⟨l,v,y⟩,eq,mot,more⟩
    cases eq
    exact .member _ _ _ _ _ _ _ _ _ _ _ _ _ _ mot more

theorem at_nested (f : T B (head :: Γ) expr) (t w : T B Γ expr)
    (b : T B (head :: expr :: Γ) block)
    (d : T B (expr :: Γ) block) (g : T B Γ goal) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx m k (nestedAt noSorts f (shift head t) (swapFirst b))
      (nestedAt noSorts w t d) g out⟩ ↔
      Introduces A hs ctx m k t w b d g (withMotive hs ctx.owner k ctx.params t w) out := by
  obtain ⟨h,r,p,s⟩ := ctx
  obtain ⟨l,v,y⟩ := out
  unfold question
  dsimp only
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    generalize moved : shift head t = _a at step
    generalize body : swapFirst b = u at step
    cases step with
    | nested _ _ _ _ _ _ _ _ _ a _ _ _ l v y mot sub =>
      have same := congrArg swapFirst body
      rw [swap_twice,swap_twice] at same
      cases same
      exact ⟨a,⟨l,v,y⟩,rfl,mot,sub⟩
  · rintro ⟨a,⟨l,v,y⟩,eq,mot,more⟩
    cases eq
    exact .nested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mot more

end RecursionSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
