module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyMember
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EarlierStandard
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Typing the standard family names before admitting the assumptions

The position, header and universe instance come from the earlier statements. The quotient and its constructor use the selected edition.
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
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace StandardMembers

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table equality
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head declared atLevel headSays const sameHead sameLevel convert sortAt prop zeroAt)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open AppliedFamily (field appAt)
open QuotientAdmission (u0 nameConst)
open QuotientMembers (member constructorOf classType quotType quotHead classHead eqHead quotientScheme)
open ThreeFamilies (Symbol M Base Host modeAt equality existence equivalence equalityFlags)
open StandardQuestions (groups quotient propext sound choose beforeSound beforeChoice)
open DeclaredFeatures (simpleAt)
open Spec (Revision)
open Spec.Revision.Controls (dataRecord propOnly)
open InductiveAdmission (declaration)
open Elimination (inside)
open FieldSorting (riseAt)
open ProjectionInputs (productAt)
open scoped UnseenValues

noncomputable section

abbrev FromLib (old : Library Symbol) := From (Issued old)
abbrev named {Ω} (i : Symbol) : T Base Ω head := declared (nameConst i)
abbrev called {Ω} (i : Symbol) (u : T Base Ω level) := atLevel (named i) u

variable {old : Library Symbol} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}
    {v : Revision} {l : T Base Ω level} {i : Symbol}

theorem seen_eq_scheme {mode : T Base [] EquationPermission.elimination} {recursion : T Base [] DeclaredFeatures.recTy}
    (present : (i,QuotientAdmission.eqScheme mode recursion) ∈ old)
    (wf : FromLib old ⟨Ω,hs,sameLevel l l⟩) :
    let eq := const (eqHead (named i) l)
    FromLib old ⟨Ω,hs,convert eq eq
      (field (sortAt noSorts l) (field (.var .zero) (field (.var (.succ .zero)) prop)))⟩ := by
  intro eq
  obtain ⟨same,atName⟩ := HeadIntroductions.seen (facts := hs) present
  have yes := HeadInstantiation.sufficient (.step atName wf)
  exact FamilyMember.typed hs (HeadLevels.sufficient (.step same wf)) yes (.more (.more .start))

theorem seen_eq (present : (i,equality v) ∈ old) (wf : FromLib old ⟨Ω,hs,sameLevel l l⟩) :
    let eq := const (eqHead (named i) l)
    FromLib old ⟨Ω,hs,convert eq eq
      (field (sortAt noSorts l) (field (.var .zero) (field (.var (.succ .zero)) prop)))⟩ := by
  rw [StandardQuestions.eq_line] at present
  exact seen_eq_scheme present wf

theorem seen_iff (hs : Facts Judged Base Ω) (present : (i,equivalence v) ∈ old) :
    let iff := const (member (named i) first)
    FromLib old ⟨Ω,hs,convert iff iff (field prop (field prop prop))⟩ := by
  intro iff
  rw [StandardQuestions.iff_line,PropextAdmission.publish_zero_eq_self] at present
  obtain ⟨same,atName⟩ := HeadIntroductions.seen (facts := hs) present
  have yes : FromLib old ⟨Ω,hs,headSays (named i)
      (declaration (zeroAt noSorts) (EquationPermission.policy v dataRecord)
        (simpleAt noSorts) (PropextAdmission.iffBlock (ConstructorLookup.flag true)))⟩ := by
    cases v <;> exact atName
  exact FamilyMember.typed hs same yes (.more (.more .start))

theorem seen_nonempty (present : (i,existence v) ∈ old) (wf : FromLib old ⟨Ω,hs,sameLevel l l⟩) :
    let ne := const (member (called i l) first)
    FromLib old ⟨Ω,hs,convert ne ne (field (sortAt noSorts l) prop)⟩ := by
  intro ne
  rw [StandardQuestions.ne_line,QuotientAdmission.publish_one_eq_forLevels] at present
  obtain ⟨same,atName⟩ := HeadIntroductions.seen (facts := hs) present
  have yes : FromLib old ⟨Ω,hs,headSays (called i l)
      (declaration (zeroAt noSorts) (EquationPermission.policy v propOnly)
        (simpleAt noSorts) (ChoiceAdmission.nonemptyBlock l))⟩ := by
    cases v <;> exact HeadInstantiation.sufficient (.step atName wf)
  exact FamilyMember.typed hs (HeadLevels.sufficient (.step same wf)) yes (.more .start)

theorem seen_quot (present : (i,quotient v) ∈ old) (wf : FromLib old ⟨Ω,hs,sameLevel l l⟩) :
    let quot := const (quotHead (called i l))
    let mk := const (classHead (called i l))
    FromLib old ⟨Ω,hs,convert quot quot (quotType l (QuotientAgreement.answer v l))⟩ ∧
    FromLib old ⟨Ω,hs,convert mk mk (classType (called i l) l)⟩ := by
  intro quot mk
  rw [quotient,QuotientAdmission.publish_one_eq_forLevels] at present
  obtain ⟨same,atName⟩ := HeadIntroductions.seen (facts := hs) present
  have yes : FromLib old ⟨Ω,hs,headSays (called i l) (quotientScheme (named 0) l v)⟩ := by
    cases v <;> exact HeadInstantiation.sufficient (.step atName wf)
  have rule : (pageOf logicText).Closed Base (FromLib old) := (pageOf logicText).derivesBy_closed
  have ident := HeadIntroductions.member rule first (HeadLevels.sufficient (.step same wf))
  exact ⟨HeadInstantiation.constant_step (QuotientMembers.quotientMember_from hs noParameters M yes) ident,
    HeadInstantiation.constant_step (QuotientMembers.classMember_from hs yes)
      (HeadIntroductions.ctor rule first ident)⟩

end

end StandardMembers
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
