module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalCaller
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalRowTransfer
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Public signatures and equations at arbitrary caller universes

The natural family is issued once. At the caller, a motive can
mention any declared level. Its universe is supplied independently
of the block and the target of an equivalent call can have different
level syntax. Both computation rows use the same supplied level.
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
open Articles (Judged J)
open UnseenValues (sortAt saying primitive headSays sameHead)
open Mettapedia.Languages.Lean
open GuardedPremises (Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec Spec.Revision
open Spec.Revision.HistoryControls (largeNat)
open Spec.NatLitArith (natE)
open Files (Issued)
open MixedAnswers (Observation Imported)
open _root_.Lean (Name)
open FieldIndices (Scope)
open ThreeFamilies (Symbol M Base)
open NaturalEquations (page library theory zeroSlot succSlot)
open IndependentWitnesses (Entry)
open Lean4Lean (VLevel)

open NumeralHeader (named)
open ConstructorLookup (first following)
open FieldIndices.Scope (position)

namespace NaturalNames

noncomputable section

open Mettapedia.GSLT.LanguageDef
open NaturalPublication (mode)
open Elimination (oneAt under)
open AppliedFamily (field)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}

open ConstructorOrder (Slot)
open SpecializedOutput (ruleQuestion)

variable {u : VLevel}
    {s : Slot} {i : Nat}

open SelectedSpine (TermAt)

variable {ls ms : List VLevel} {n : Name} {ci : ConstInfo} {df : Spec.Equation}

theorem emit {eqn : J Base Ω} (proof : From (Issued library) ⟨Ω,hs,eqn⟩) : Observation library hs eqn :=
  MixedAnswers.observe M NaturalMembers.ordered (fun _ m => m) proof

theorem introduce {w : TermAt Symbol (params U)} {A : Expr}
    (read : (vocabulary U).write A = some w)
    (header : From (Issued library) ⟨params U,context Symbol U,
       headSays ((vocabulary U).constantAt n ls) (saying w primitive)⟩)
    (same : From (Issued library) ⟨params U,context Symbol U,
       sameHead ((vocabulary U).constantAt n ls) ((vocabulary U).constantAt n ms)⟩) :
    Imported library (vocabulary U) (context Symbol U) n ls ms A :=
  ⟨w,primitive,read,emit header,emit same⟩

theorem fixed_arity (entry : Entry theory U .safe n ls ms ci) (size : ci.uvars = 0) :
    ls = [] ∧ ms = [] :=
  ⟨List.length_eq_zero_iff.mp (entry.arity.trans size),
    List.length_eq_zero_iff.mp (entry.same.length_eq.symm.trans (entry.arity.trans size))⟩

theorem imported (entry : Entry theory U .safe n ls ms ci) :
    Imported library (vocabulary U) (context Symbol U) n ls ms (ci.type.instL ls) := by
  have ctx := initial_context U
  have closed : (pageOf logicText).Closed Base (From (Issued library)) :=
    (pageOf logicText).derivesBy_closed
  have rootName := HeadIntroductions.member closed first (same_name (context Symbol U))
  have nat : (vocabulary U).write natE = some natType := by
    rw [natE,Scope.write,(layout U).typeOf]
  obtain ⟨hit,rfl⟩ := NaturalConversion.visible entry.seen
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · obtain ⟨rfl,rfl⟩ := fixed_arity entry rfl
    refine introduce (w := sortAt noSorts (oneAt noSorts)) ?_ ?_ ?_
    · change (vocabulary U).write (.sort (.succ .zero)) = _
      rw [Scope.write,ctx.scale.succ,ctx.scale.zero]
      rfl
    · change From _ ⟨_,_,headSays ((vocabulary U).constantAt natName []) _⟩
      rw [(layout U).typeOf]
      exact type_header ctx.locals
    · change From _ ⟨_,_,sameHead ((vocabulary U).constantAt natName []) ((vocabulary U).constantAt natName [])⟩
      rw [(layout U).typeOf]
      exact rootName
  · obtain ⟨rfl,rfl⟩ := fixed_arity entry rfl
    refine introduce (w := natType) nat ?_ ?_
    · change From _ ⟨_,_,headSays ((vocabulary U).constantAt natZeroName []) _⟩
      rw [(layout U).zero]
      exact zero_header ctx.locals
    · change From _ ⟨_,_,sameHead ((vocabulary U).constantAt natZeroName []) ((vocabulary U).constantAt natZeroName [])⟩
      rw [(layout U).zero]
      exact HeadIntroductions.ctor closed first rootName
  · obtain ⟨rfl,rfl⟩ := fixed_arity entry rfl
    refine introduce (w := field natType (under natType)) ?_ ?_ ?_
    · exact ProjectionSpelling.product.mpr ⟨_,_,nat,ArithmeticContext.lift nat,rfl⟩
    · change From _ ⟨_,_,headSays ((vocabulary U).constantAt natSuccName []) _⟩
      rw [(layout U).succ]
      exact succ_header ctx.locals
    · change From _ ⟨_,_,sameHead ((vocabulary U).constantAt natSuccName []) ((vocabulary U).constantAt natSuccName [])⟩
      rw [(layout U).succ]
      exact HeadIntroductions.ctor closed (following first) rootName
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show ls.length = 1 from entry.arity)
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp entry.same.length_eq.symm
    obtain ⟨w,read,header⟩ := rec_header (entry.left u List.mem_cons_self)
    refine introduce read ?_ ?_
    · change From _ ⟨_,_,headSays ((vocabulary U).constantAt recName [u]) _⟩
      rw [recursor_at]
      exact header
    · change From _ ⟨_,_,sameHead ((vocabulary U).constantAt recName [u])
        ((vocabulary U).constantAt recName [v])⟩
      rw [recursor_at,recursor_at]
      obtain ⟨I⟩ := exists_interpretation Base
      have eq : u ≈ v := by cases entry.same with | cons level _ => exact level
      exact RecursorHeads.congruence closed rootName ((LevelFacts.levels M I library
        (entry.left _ List.mem_cons_self) (entry.right _ List.mem_cons_self)).mpr eq)

theorem at_caller (U : Nat) (u : VLevel) (hit : (ConstructorOrder.table natDecl)[i]? = some s) :
    let df := EquationRegistration.row largeNat page.policy i s
    ∃ out : EquationSteps.Equation Base (params U),
      From (Issued library) ⟨params U,context Symbol U,
        ruleQuestion (named 0) ((vocabulary U).universeAt u) natDecl contents s out⟩ ∧
      (vocabulary U).write (df.lhs.instL [u]) = some out.left ∧
      (vocabulary U).write (df.rhs.instL [u]) = some out.right ∧
      (vocabulary U).write (df.type.instL [u]) = some out.type := by
  intro df
  have start := ready (initial_context U)
  have declared := at_slot hit
  have valid : RecursorQuestions.Request.valid internal (.ruleOf i s) := SpecializedOutput.at_slot declared
  obtain ⟨out,found,_⟩ := MotivePolicy.unique u start (MethodContext.issued library) valid
  erw [SpecializedOutput.rule_input _ _ _ page.input.shape] at found
  have result := (SpecializedOutput.rule_iff (vocabulary U) (named 0) u page.input.shape start
    (MethodContext.issued library) (p := page.policy) rfl declared out).mp found
  obtain ⟨left,right,ty⟩ := result
  change (MotiveInstance.prepared (vocabulary U) (named 0) u internal).write _ = _ at left right ty
  rw [prepared,DisplayedRecursor.fixed (show DisplayedRecursor.Canonical largeNat.d from NaturalEquations.canonical)]
    at left right ty
  exact ⟨out,found,left,right,ty⟩

theorem equation (wf : u.WF U) (hit : (ConstructorOrder.table natDecl)[i]? = some s) (firstSlot : s.family = 0) :
    PrimitiveEquation.Row library (vocabulary U) (context Symbol U)
      (EquationRegistration.row largeNat page.policy i s) [u] := by
  obtain ⟨out,answer,left,right,ty⟩ := at_caller U u hit
  refine ⟨out.left,out.right,out.type,left,right,ty,PrimitiveEquation.Input.recursor
    (h := named 0) (m := (vocabulary U).universeAt u) (l := oneAt noSorts)
    (r := NumeralHeader.recursiveAt noSorts) (e := mode .large) (b := contents)
    (k := position s.family) (i := position s.ordinal) (emit (published _).generated)
    (emit (into wf)) (emit answer) ?_ ?_⟩
  · exact emit (EquationPermission.available noParameters M (D := From (Issued library))
      (pageOf logicText).derivesBy_closed (context Symbol U)).1
  · rw [firstSlot]
    exact emit (MajorSteps.first_member (MajorSteps.issued library) (MajorSteps.levels Symbol U) _ _)

theorem authorized (enabled : theory.equations df) (wf : ∀ l ∈ ls, l.WF U) (size : ls.length = df.uvars) :
    PrimitiveEquation.Row library (vocabulary U) (context Symbol U) df ls := by
  rcases NaturalConversion.active enabled with rfl | rfl
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show ls.length = 1 from size)
    exact equation (i := 0) (s := zeroSlot) (wf _ List.mem_cons_self) (by rw [NaturalEquations.table]; rfl) rfl
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show ls.length = 1 from size)
    exact equation (i := 1) (s := succSlot) (wf _ List.mem_cons_self) (by rw [NaturalEquations.table]; rfl) rfl

theorem caller_entries (U : Nat) : ConversionLibrary.Entries M library theory U .safe (vocabulary U) where
  levels := rfl
  signatures := fun _ _ _ _ entry => imported entry
  bodies := by
    intro n ls ci v entry body
    rw [NaturalConversion.no_delta entry.seen] at body
    cases body
  equations := fun _ _ enabled _ _ _ _ valid size => authorized enabled valid size
  numbers := fun _ => ⟨_,NumeralHeader.from_library M (layout U) NaturalMembers.ordered NaturalMembers.present⟩
  earlier := by nofun

theorem caller_projections (U : Nat) : ProjectionLibrary.Covers M library theory U .safe (vocabulary U) :=
  ProjectionLibrary.disabled NaturalConversion.no_fields

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
