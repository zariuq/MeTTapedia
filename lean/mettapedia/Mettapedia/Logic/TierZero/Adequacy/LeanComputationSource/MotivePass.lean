module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotivePrefix
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From the first motive to the last constructor

The two scopes coincide at the start. In the first, the arities
use only the parameters. In the second, the eventual method types
can also refer to the motive variables.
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

namespace MotivePass

open Elimination (under block formerAt whereAt)
open BlockFormation (nestedAt)
open UnseenValues (head)
open ContainerInstance (shift substitute)
open RecursionInstances (withMotive withFamily real supply)
open RecursionSteps (question)
open FieldIndices.Scope (position)
open FamilyIndices (outside)
open MotiveTable (ArgsIn later)
open MotivePrefix (Member Prefix)
open MethodTargets (code)
open MethodRows (Permits)
open EquationRendering (Writes)
open Mettapedia.Languages.Lean
open Spec.RecursorQuestions (Request)
open Spec.RecursorPrefix (afterParameters)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}

/-- Read the two views of a declaration together. A public type
has a fresh family name. A restored type supplies the subject
explicitly. Only the syntax and the input environment are aligned. -/
inductive Aligned (decl : InductDecl) :
    {Γ : List (Ty H V)} → Facts Judged B Γ → MethodSteps.State B Γ →
      FieldIndices.Scope B Γ → FieldIndices.Scope B Γ → ArgsIn B Γ →
      Nat → T B (head :: Γ) block → T B Γ block → Prop
  | methods {Γ : List (Ty H V)} {hs : Facts Judged B Γ} {ctx : MethodSteps.State B Γ}
      {live : FieldIndices.Scope B Γ} {params : ArgsIn B Γ}
      {b : T B (head :: Γ) seqTy} {d : T B Γ seqTy} (base : FieldIndices.Scope B Γ) :
      MethodRows.Aligned hs ctx live params decl 0 0 (ConstructorOrder.table decl) b d →
      Aligned decl hs ctx base live params decl.ntypes (whereAt noSorts b) (whereAt noSorts d)
  | member {Γ : List (Ty H V)} {hs : Facts Judged B Γ} {ctx : MethodSteps.State B Γ}
      {base live : FieldIndices.Scope B Γ} {params : ArgsIn B Γ} {k : Nat}
      {t : T B Γ expr} {b : T B (head :: expr :: Γ) block} {d : T B (expr :: Γ) block} :
      Member base decl k t (real ctx.owner (position k) ctx.params) →
      Aligned decl (withFamily hs ctx.owner (position k) ctx.params t) ctx.enter
        (outside base) live.push (later params) (k+1) (supply b ctx.params (position k))
        (under (substitute d (real ctx.owner (position k) ctx.params))) →
      Aligned decl hs ctx base live params k (formerAt noSorts (shift head t) (swapFirst b))
        (formerAt noSorts t d)
  | nested {Γ : List (Ty H V)} {hs : Facts Judged B Γ} {ctx : MethodSteps.State B Γ}
      {base live : FieldIndices.Scope B Γ} {params : ArgsIn B Γ} {k : Nat}
      {t w : T B Γ expr} {b : T B (head :: expr :: Γ) block} {d : T B (expr :: Γ) block}
      (f : T B (head :: Γ) expr) :
      Member base decl k t w →
      Aligned decl (withMotive hs ctx.owner (position k) ctx.params t w) ctx.enter
        (outside base) live.push (later params) (k+1) (supply b ctx.params (position k))
        (under (substitute d w)) →
      Aligned decl hs ctx base live params k (nestedAt noSorts f (shift head t) (swapFirst b))
        (nestedAt noSorts w t d)

variable {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    {ctx : MethodSteps.State B Γ} {base live : FieldIndices.Scope B Γ}
    {params values : ArgsIn B Γ} {decl : InductDecl} {k : Nat} {m : T B Γ level}
    {b : T B (head :: Γ) block} {d : T B Γ block} {r : Request}
    [DecidableEq V] (lib : MethodContext.Library A)
include lib

theorem agrees (valid : r.valid decl)
    (pre : Prefix hs ctx base live params values decl k m)
    (rows : Aligned decl hs ctx base live params k b d)
    (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx m (position k) b d (code ctx r) out⟩ ↔
      Permits ctx (ConstructorOrder.table decl) ∧ Writes live (afterParameters decl k r) out := by
  have clean := fun j h => (lib.separate j h).recursion
  induction rows with
  | methods base endRows =>
    rw [RecursionSteps.at_methods clean (fun j h => (pre.locals.separate j h).recursion),
      RecursorPrefix.begin_methods]
    exact MethodPass.whole lib valid pre.finish endRows out
  | member entry _ ih =>
    rw [RecursionSteps.at_member clean (fun j h => (pre.locals.separate j h).recursion)]
    exact MotivePrefix.introduce lib pre entry _ _ _ _ out (ih (pre.enter_named entry))
  | nested _ entry _ ih =>
    rw [RecursionSteps.at_nested clean (fun j h => (pre.locals.separate j h).recursion)]
    exact MotivePrefix.introduce lib pre entry _ _ _ _ out (ih (pre.enter entry))

end MotivePass
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
