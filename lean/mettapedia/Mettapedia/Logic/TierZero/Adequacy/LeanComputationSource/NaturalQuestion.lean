module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalShapes
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Uniqueness of the two natural recursor rows in open contexts

A query in a larger telescope has the same block text. The generic
recursor theorem identifies every answer with the unique rendering
of the relevant equation at its supplied motive universe.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Judged)
open UnseenValues (sortAt)
open Mettapedia.Languages.Lean
open GuardedPremises (Facts)
open Ordinary (From)
open CodedDerivations
open Spec Spec.Revision
open Spec.Revision.HistoryControls (largeNat)
open Files (Issued)
open FieldIndices (Scope)
open ThreeFamilies (Symbol Base)
open NaturalEquations (page library)
open Lean4Lean (VLevel)

open NumeralHeader (named)

namespace NaturalNames

noncomputable section

open Mettapedia.GSLT.LanguageDef
open Elimination (closedAt)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}
    {D : ReadbackScope.Reader Symbol U (book U).names}

open Spec.Revision.CanonicalRecursion (display)
open MotiveTemplate (template)
open ConstructorOrder (Slot)
open SpecializedOutput (ruleQuestion)
open EquationRegistration (row)

variable {env : Scope Base Ω} {Γ : List LocalDecl} {u : VLevel}
    {s : Slot} {i : Nat}

theorem written (ctx : (book U).Context env hs Γ D) :
    NestedDeclaration.text env largeNat = some contents := by
  change some (closedAt noSorts (sortAt noSorts (env.universeAt (.succ .zero)))
    (NumeralHeader.pairAt noSorts)) = _
  rw [ctx.scale.succ,ctx.scale.zero]
  rfl

theorem ready (ctx : (book U).Context env hs Γ D) :
    MotivePolicy.Ready env (named 0) hs (template (display natDecl)) contents :=
  NestedDeclaration.generic page.input page.external env (named 0) (written ctx) (fresh ctx.locals)

theorem at_slot (hit : (ConstructorOrder.table natDecl)[i]? = some s) :
    (ConstructorOrder.table (display largeNat.d))[i]? = some s := by
  rwa [DisplayedRecursor.fixed (show DisplayedRecursor.Canonical largeNat.d from NaturalEquations.canonical)]

theorem determined (ctx : (book U).Context env hs Γ D)
    (hit : (ConstructorOrder.table natDecl)[i]? = some s)
    {x y : EquationSteps.Equation Base Ω}
    (first : From (Issued library) ⟨Ω,hs,ruleQuestion (named 0) (env.universeAt u) natDecl contents s x⟩)
    (second : From (Issued library) ⟨Ω,hs,ruleQuestion (named 0) (env.universeAt u) natDecl contents s y⟩) :
    x = y := by
  have exactAt := SpecializedOutput.rule_iff env (named 0) u page.input.shape (ready ctx)
    (MethodContext.issued library) (p := page.policy) rfl (at_slot hit)
  exact (((exactAt y).mp second).iff x).mp ((exactAt x).mp first)

theorem at_issue (u : VLevel) (hit : (ConstructorOrder.table natDecl)[i]? = some s) :
    let df := row largeNat page.policy i s
    ∃ out : EquationSteps.Equation Base [],
      From (Issued library) ⟨[],[],ruleQuestion (named 0) (root.universeAt u) natDecl contents s out⟩ ∧
      NaturalEquations.scope.write (df.lhs.instL [u]) = some out.left ∧
      NaturalEquations.scope.write (df.rhs.instL [u]) = some out.right ∧
      NaturalEquations.scope.write (df.type.instL [u]) = some out.type := by
  intro df
  have declared := at_slot hit
  obtain ⟨out,rendered,_⟩ := IssuedRecursor.output page (a := 0) (m := u) declared rfl
  have answer := (PublicAnswers.rule_iff page 0 u library declared rfl out).mpr rendered
  have spelling := RecursiveScope.rendered page 0 u (ContainerParameters.ordinary (by decide +kernel))
    declared rfl rendered
  rw [DisplayedRecursor.fixed (show DisplayedRecursor.Canonical largeNat.d from NaturalEquations.canonical)]
    at spelling
  exact ⟨out,answer,spelling⟩

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
