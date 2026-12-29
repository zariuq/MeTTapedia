module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalHistory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PrimitiveRecursor
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# All reference conversions after the natural numbers declaration

The four visible records and the two enabled equations determine the
library interface. The recursor may be instantiated at any closed
level and the two heads being compared may use different levels.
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
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image Policy)
open UnseenValues (expr level head sortAt convert saying primitive headSays sameHead declared)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec Spec.Revision
open Spec.Revision.HistoryControls (largeNat)
open Spec.NatLitArith (natE binTy)
open Files (Names Issued)
open DeclarationOrder (Library)
open MixedAnswers (Observation Compared Spelled Imported)
open _root_.Lean (Name)
open LeanDeclarations.Revised (Admits)
open FieldIndices (Scope)
open ThreeFamilies (Symbol M Base Host)
open NaturalPublication (line oneLevel header family)
open NaturalEquations (page scope library theory zeroSlot succSlot)
open IndependentWitnesses (Piece Entry)
open Lean4Lean (VLevel)

namespace NaturalConversion

noncomputable section

abbrev recInfo := page.policy.record natDecl false 0
abbrev firstRule := EquationRegistration.row largeNat page.policy 0 zeroSlot
abbrev nextRule := EquationRegistration.row largeNat page.policy 1 succSlot

theorem admission : Admits .standard .empty (.family largeNat) :=
  (FamilyAdmission.admissible Theory.init).mpr (NaturalHistory.proposal.basis .standard)

theorem publicGroup : PublicExtension.Consequences page 0 [] :=
  NaturalHistory.proposal.publishes Theory.init NaturalHistory.decisions (by simp)

theorem records :
    largeNat.records = [natInductInfo,natZeroInfo,natSuccInfo,recInfo] := by
  rw [Layout.Request.records,RecursorImport.exact_records page]
  rfl

theorem laws :
    (Core.Event.family largeNat).rules .empty = [firstRule,nextRule] := by
  rfl

variable {n : Name} {ci : ConstInfo} {ls ms : List VLevel} {df : Spec.Equation}

theorem visible (found : theory.visible.lookup n = some ci) :
    ci ∈ [natInductInfo,natZeroInfo,natSuccInfo,recInfo] ∧ ci.name = n := by
  change (theory.env.lookup n).map ConstInfo.hideProof = some ci at found
  obtain ⟨raw,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  rcases admission.lookup_iff.mp hit with ⟨position,rfl⟩ | impossible
  · change raw ∈ largeNat.records at position
    rw [records] at position
    have same : raw.hideProof = raw := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at position
      rcases position with rfl | rfl | rfl | rfl <;> rfl
    exact ⟨same.symm ▸ position,congrArg ConstInfo.name same⟩
  · cases impossible

theorem no_delta (found : theory.visible.lookup n = some ci) : ci.deltaValue? = none := by
  have pos := (visible found).1
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at pos
  rcases pos with rfl | rfl | rfl | rfl <;> rfl

theorem active (enabled : theory.equations df) : df = firstRule ∨ df = nextRule := by
  rcases (admission.equations_iff Theory.init).mp enabled with hit | ⟨_,bad,_⟩
  · rw [laws] at hit
    simpa only [List.mem_cons,List.mem_nil_iff,or_false] using hit
  · cases bad

theorem fixed {c : Name} {d : ConstInfo} (entry : Entry theory 0 .safe c ls ms d) (size : d.uvars = 0) :
    ls = [] ∧ ms = [] :=
  ⟨List.eq_nil_of_length_eq_zero (entry.arity.trans size),
    List.eq_nil_of_length_eq_zero (entry.same.length_eq.symm.trans (entry.arity.trans size))⟩

theorem signature (entry : Entry theory 0 .safe n ls ms ci) :
    Imported library scope [] n ls ms (ci.type.instL ls) := by
  obtain ⟨position,rfl⟩ := visible entry.seen
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at position
  rcases position with rfl | rfl | rfl | rfl
  · obtain ⟨rfl,rfl⟩ := fixed entry rfl
    exact NaturalMembers.cites NaturalMembers.layout.1 rfl NaturalMembers.heads.1 NaturalMembers.self
  · obtain ⟨rfl,rfl⟩ := fixed entry rfl
    have key : scope.write natE = some NaturalMembers.typeOf := by
      rw [natE,Scope.write,NaturalMembers.layout.1]; rfl
    exact NaturalMembers.cites NaturalMembers.layout.2.1 key NaturalMembers.heads.2.1
      (HeadIntroductions.ctor (pageOf logicText).derivesBy_closed _ NaturalMembers.self)
  · obtain ⟨rfl,rfl⟩ := fixed entry rfl
    have key : scope.write natE = some NaturalMembers.typeOf := by
      rw [natE,Scope.write,NaturalMembers.layout.1]; rfl
    have fn : scope.write (.forallE natE natE) =
        some (AppliedFamily.field NaturalMembers.typeOf (Elimination.under NaturalMembers.typeOf)) :=
      ProjectionSpelling.product.mpr ⟨_,_,key,ArithmeticContext.lift key,rfl⟩
    exact NaturalMembers.cites NaturalMembers.layout.2.2 fn NaturalMembers.heads.2.2
      (HeadIntroductions.ctor (pageOf logicText).derivesBy_closed _ NaturalMembers.self)
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show ls.length = 1 from entry.arity)
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (entry.same.length_eq.symm.trans rfl)
    have same : u ≈ v := by
      cases entry.same with
      | cons eq _ => exact eq
    have answer := RecursorImport.supplied page 0 [] (i := 0) (u := u) (w := v) publicGroup
      (ContainerParameters.ordinary (by decide +kernel)) rfl (by decide +kernel)
      (entry.left _ List.mem_cons_self) (entry.right _ List.mem_cons_self) (fun _ => same)
    rw [PublicAnswers.signature,DisplayedRecursor.fixed (show DisplayedRecursor.Canonical largeNat.d from NaturalEquations.canonical)] at answer
    exact answer

theorem equation (registered : theory.equations df) (wf : ∀ l ∈ ls, l.WF 0) (count : ls.length = df.uvars) :
    PrimitiveEquation.Row library scope [] df ls := by
  have present : (0,page.line) ∈ library := by
    rw [NaturalEquations.header_eq]
    exact NaturalMembers.present
  have obtainRow {i : Nat} {s : ConstructorOrder.Slot}
      (hit : (ConstructorOrder.table natDecl)[i]? = some s)
      (whereAt : s.family = 0)
      (len : ls.length = 1) :
      PrimitiveEquation.Row library scope [] (EquationRegistration.row largeNat page.policy i s) ls := by
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp len
    exact PrimitiveRecursor.original page (u := u) NaturalMembers.ordered present
      (ContainerParameters.ordinary (by decide +kernel)) NaturalEquations.canonical
      (wf _ List.mem_cons_self) hit rfl (by rw [whereAt]; decide +kernel)
  rcases active registered with rfl | rfl
  · exact obtainRow (i := 0) (s := zeroSlot) (by rw [NaturalEquations.table]; rfl) rfl count
  · exact obtainRow (i := 1) (s := succSlot) (by rw [NaturalEquations.table]; rfl) rfl count

theorem entries : ConversionLibrary.Entries M library theory 0 .safe scope where
  levels := rfl
  signatures := fun _ _ _ _ h => signature h
  bodies := by
    intro _ _ _ _ seen body
    rw [no_delta seen.seen] at body
    cases body
  equations := fun _ _ h _ _ _ _ wf count => equation h wf count
  numbers := fun _ => ⟨_,NaturalAddition.numerals⟩
  earlier := by nofun

theorem no_fields (n : Name) :
    theory.allow Features.projections n = false ∧ theory.allow Features.eta n = false := by
  have find : theory.index n =
      if Spec.nameEqB natName n then some {HistoryControls.plain with large := true} else none := by
    let first := natDecl.types[0]'(by decide)
    let flags := {HistoryControls.plain with large := true}
    change (([(first,flags)].find? (fun p => nameEqB p.1.name n)).map Prod.snd).orElse (fun _ => none) = _
    rw [List.find?_cons,List.find?_nil]
    rw [show (first,flags).1.name = natName from rfl]
    cases nameEqB natName n <;> rfl
  rw [Theory.allow,Theory.allow,find]
  split <;> exact ⟨rfl,rfl⟩

theorem projection : ProjectionLibrary.Covers M library theory 0 .safe scope :=
  ProjectionLibrary.disabled no_fields

theorem every {Ω : List (Ty H Empty)} {env : Scope Base Ω} {hs : Facts Judged Base Ω}
    {Γ : List LocalDecl} {x y A : Expr}
    (path : OpenContributions.Extension scope env hs Γ) (proof : Revision.Derives theory 0 .safe Γ x y A) :
    Spelled env x y A (fun l r a => ∀ F : Host, ContextualAnswer.Selected F (Issued library)
      ⟨Ω,hs,convert l r a⟩) :=
  ReferenceConversion.selected entries projection proof path

end
end NaturalConversion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
