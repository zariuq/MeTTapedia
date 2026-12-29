module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleNames
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleTyping
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FixedOpening

/-!
# The public directory in a term question after a schedule

The directory is calculated from the publications. The reference
names are precisely the safe constants visible in the final theory.
At any caller arity, the established history supplies the safety and
universe bounds needed for a reference constant.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open PublicDirectory (Book)
open ThreeFamilies (Symbol)
open Revision
open MutualBranches (canonical)

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open Articles (Judged)
open DeclarationOrder (after)
open Files (Names)
open FieldIndices (Scope)
open NameCoverage (Active)
open Lean4Lean (VLevel)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open PublicPage (Page)
open ValueWords (reading)
open IssuedVocabulary (Preserves)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {e : Entry} {g : Subject} {ci : ConstInfo} {U other : Nat} {us : List VLevel}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {h : T (Names N) Ω head}

theorem Subject.direct (g : Subject) : MemberReferences.Direct g.request.d := by
  cases g with
  | standard family => exact family.direct
  | branches b => exact ⟨MutualBranches.public_only b canonical,
      MutualBranches.stated b canonical,MutualBranches.patterns b canonical⟩

theorem Subject.page (g : Subject) (M : Places N) (D : Book N) (f : Symbol → N) :
    ∃ t, ∃ page : Page M t .v438 g.request,
      page.src = D.scope M g.request.d.uvars ∧ page.line = NameTransport.move f g.original ∧
      page.flags = g.features := by
  cases g with
  | standard family =>
    obtain ⟨page,src,line,flags⟩ := CallerLevels.relocate f family.page family.internal M D
    rw [family.exact_line] at line
    exact ⟨_,page,src,line,flags⟩
  | branches b =>
    obtain ⟨page,statement,mode,_⟩ := MutualBranches.presentation b
    obtain ⟨next,src,line,flags⟩ := CallerLevels.relocate f page (MutualBranches.internal_family b canonical) M D
    rw [statement] at line
    exact ⟨_,next,src,line,flags.trans mode⟩

theorem allowed (large : Bool) (e : Entry)
    (member : ci ∈ LeanDeclarations.Revised.records .empty (event large e)) :
    constAllowed .safe ci := by
  cases e with
  | standard item =>
    rw [← (stationary large (.standard item) member).1]
    exact CanonicalSchedule.safe_item large item member
  | family b =>
    have facts := TypeFormation.public_flags (Subject.branches b).actual member
    have low : (Subject.branches b).request.isUnsafe = false := rfl
    simp [constAllowed,facts.2.1,facts.2.2.1,low]

theorem stored (large : Bool) (good : ordered [] xs = true) (used : e ∈ published xs)
    (member : ci ∈ LeanDeclarations.Revised.records .empty (event large e)) :
    (finalTheory large xs).visible.lookup ci.name = some ci := by
  have observed := CanonicalSchedule.published_record Theory.init ((reference large).mpr good).1
    (posted large used) member
  rw [Theory.visible,(library large good).2.1.valid.revision]
  exact (Env.lookup_hideProofs observed).trans (congrArg some (stationary large e member).1)

theorem certified (large : Bool) (good : ordered [] xs = true) (used : e ∈ published xs)
    (member : ci ∈ LeanDeclarations.Revised.records .empty (event large e))
    (valid : HeadDirectory.Good U us) (size : us.length = ci.uvars) :
    IndependentWitnesses.Entry (finalTheory large xs) U .safe ci.name us us ci := by
  have hit := stored large good used member
  have safe := allowed large e member
  have history := (library large good).2.1
  exact ⟨hit,safe,NameCoverage.signature history (.of_history rfl history) hit safe,
    valid,valid,size,ReferenceConversion.reflexive _⟩

variable [DecidableEq N]

def account (M : Places N) (D : Index N) (f : Key → N) (large : Bool) (xs : List Command) (U : Nat) :
    CoreReadback.Book N U :=
  ⟨M,Active (finalTheory large xs),finalTheory large xs,.safe,
    (directory f large xs D).book.scope M U,after [] (article f large xs),.introduced⟩

theorem identified (M : Places N) (D : Index N) (f : Key → N) (large : Bool)
    (good : ordered [] xs = true) (used : e ∈ published xs)
    (member : ci ∈ LeanDeclarations.Revised.records .empty (event large e))
    (valid : HeadDirectory.Good U us) (size : us.length = ci.uvars)
    (key : env.constantAt ci.name us = h) :
    FixedTarget.Named (account M D f large xs U) env h :=
  ⟨_,_,_,certified large good used member valid size,key⟩

theorem open_layout
    (path : (reading (account M D f large xs U) other).path
      ((directory f large xs D).book.scope M U) env hs Γ) :
    FixedTarget.Layout (directory f large xs D).book env :=
  .layers (Preserves.layers (D := reading (account M D f large xs U) other) path)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
