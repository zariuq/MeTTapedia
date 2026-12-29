module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalAgreement
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Exact open declaration and recursor questions for the natural family

Both the source and each interpreter recover the actual public name,
the ordinal of the constructor, the level of the motive and the three
terms of its computation equation. These questions require no
hypotheses about the arithmetic methods of the language.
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
open UnseenValues (expr level)
open Mettapedia.Languages.Lean
open GuardedPremises (Facts)
open Ordinary (From)
open CodedDerivations
open Spec Spec.Revision
open Spec.Revision.HistoryControls (largeNat)
open Files (Issued)
open FieldIndices (Scope)
open ThreeFamilies (Symbol Base Host)
open NaturalEquations (page library zeroSlot succSlot)
open Lean4Lean (VLevel)

open NumeralHeader (named)
open FieldIndices.Scope (position)

namespace NaturalNames

noncomputable section

open Mettapedia.GSLT.LanguageDef
open NaturalPublication (mode)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}
    {D : ReadbackScope.Reader Symbol U (book U).names}

open IssuedVocabulary (Preserves Stack)
open ConstructorOrder (Slot)
open SpecializedOutput (ruleQuestion)
open RecursorConclusions (demand)
open ConstructorMember (ctorName)
open ConstructorLookup (pos)
open MethodSources (ruleOfAt)

variable {env : Scope Base Ω} {Γ : List LocalDecl} {u : VLevel}
    {s : Slot} {i : Nat}

theorem stack_into (stack : Stack (vocabulary U) env hs) (wf : u.WF U) :
    From (Issued library) ⟨Ω,hs,RecursorTarget.ask (mode .large) (env.universeAt u)⟩ := by
  induction stack with
  | start => exact into wf
  | push _ keep ih =>
    exact Substitutive.more (MixedTransport.move library)
      (Substitutive.weaken (MixedTransport.move library) [expr] ih) (fun _ h => keep h)

theorem single_family (hit : (ConstructorOrder.table natDecl)[i]? = some s) : s.family = 0 := by
  rw [NaturalEquations.table] at hit
  cases i with
  | zero => obtain rfl := Option.some.inj hit; rfl
  | succ i =>
    cases i with
    | zero => obtain rfl := Option.some.inj hit; rfl
    | succ i => simp at hit

def Written (env : Scope Base Ω) (u : VLevel) (s : Slot) (i : Nat) (out : EquationSteps.Equation Base Ω) :=
  let df := EquationRegistration.row largeNat page.policy i s
  env.write (df.lhs.instL [u]) = some out.left ∧
  env.write (df.rhs.instL [u]) = some out.right ∧
  env.write (df.type.instL [u]) = some out.type

variable [Preserves D] (path : D.path (vocabulary U) env hs Γ) (ctx : (book U).Context env hs Γ D)
include path ctx

theorem at_row (hit : (ConstructorOrder.table natDecl)[i]? = some s) (wf : u.WF U)
    (out : EquationSteps.Equation Base Ω) :
    From (Issued library) ⟨Ω,hs,ruleQuestion (named 0) (env.universeAt u) natDecl contents s out⟩ ↔
      Written env u s i out := by
  obtain ⟨z,answer,l,r,t⟩ := packet (Preserves.stack (D := D) path) hit (single_family hit) wf
  constructor
  · intro given
    obtain rfl := determined ctx hit given answer
    exact ⟨l.word,r.word,t.word⟩
  · rintro ⟨left,right,ty⟩
    have same : out = z := by
      cases out
      cases z
      rw [EquationSteps.Equation.mk.injEq]
      exact ⟨Option.some.inj (left.symm.trans l.word),Option.some.inj (right.symm.trans r.word),
        Option.some.inj (ty.symm.trans t.word)⟩
    exact same.symm ▸ answer

theorem selected_row (F : Host) (hit : (ConstructorOrder.table natDecl)[i]? = some s) (wf : u.WF U)
    (out : EquationSteps.Equation Base Ω) :
    ContextualAnswer.Selected F (Issued library)
      ⟨Ω,hs,ruleQuestion (named 0) (env.universeAt u) natDecl contents s out⟩ ↔ Written env u s i out :=
  (selected_fact F ctx.locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)).trans (at_row path ctx hit wf out)

theorem rule_at (k j : T Base Ω pos) (m : T Base Ω level) (out : EquationSteps.Equation Base Ω) :
    From (Issued library) ⟨Ω,hs,RecursorTarget.ask (mode .large) m⟩ ∧
    From (Issued library) ⟨Ω,hs,demand (named 0) m (NumeralHeader.recursiveAt noSorts)
      contents (ruleOfAt noSorts (ctorName (named 0) k j)) out.left out.right out.type⟩ ↔
    ∃ u : VLevel, ∃ i s, u.WF U ∧ m = env.universeAt u ∧ (ConstructorOrder.table natDecl)[i]? = some s ∧
      k = position s.family ∧ j = position s.ordinal ∧ Written env u s i out := by
  constructor
  · rintro ⟨target,answer⟩
    obtain ⟨u,wf,rfl⟩ := TargetLevel.level ctx target
    obtain ⟨n,l,m,ek,ej,found,lt⟩ := (RecursorRanges.request ctx.locals bounds answer).method
    obtain ⟨rfl,rfl | rfl⟩ := indices found lt
    · have hit : (ConstructorOrder.table natDecl)[0]? = some zeroSlot := by rw [NaturalEquations.table]; rfl
      subst k j
      exact ⟨u,0,zeroSlot,wf,rfl,hit,rfl,rfl,(at_row path ctx hit wf out).mp answer⟩
    · have hit : (ConstructorOrder.table natDecl)[1]? = some succSlot := by rw [NaturalEquations.table]; rfl
      subst k j
      exact ⟨u,1,succSlot,wf,rfl,hit,rfl,rfl,(at_row path ctx hit wf out).mp answer⟩
  · rintro ⟨u,i,s,wf,rfl,hit,rfl,rfl,word⟩
    exact ⟨stack_into (Preserves.stack (D := D) path) wf,(at_row path ctx hit wf out).mpr word⟩

theorem selected_rule (F : Host) (k j : T Base Ω pos) (m : T Base Ω level)
    (out : EquationSteps.Equation Base Ω) :
    ContextualAnswer.Selected F (Issued library) ⟨Ω,hs,RecursorTarget.ask (mode .large) m⟩ ∧
    ContextualAnswer.Selected F (Issued library) ⟨Ω,hs,demand (named 0) m (NumeralHeader.recursiveAt noSorts)
      contents (ruleOfAt noSorts (ctorName (named 0) k j)) out.left out.right out.type⟩ ↔
    ∃ u : VLevel, ∃ i s, u.WF U ∧ m = env.universeAt u ∧ (ConstructorOrder.table natDecl)[i]? = some s ∧
      k = position s.family ∧ j = position s.ordinal ∧ Written env u s i out :=
  (and_congr (selected_fact F ctx.locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))
    (selected_fact F ctx.locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl))).trans
      (rule_at path ctx k j m out)

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
