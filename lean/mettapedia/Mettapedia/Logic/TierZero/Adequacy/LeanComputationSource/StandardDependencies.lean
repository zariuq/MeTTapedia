module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardDirectory

/-!
# Exact dependencies of the standard requests

Inverting a request identifies the source address of each
dependency. The paired directory supplies the corresponding records.
Conversely, those records identify the entries needed to instantiate
the source declarations. Every result applies at the current prefix,
including when a prerequisite is absent.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations
open FamilyFormation
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Controls (dataRecord propOnly)
open DeclarationOrder (Library Allows)
open ThreeFamilies (Symbol Base equalityFlags modeAt)
open QuotientAdmission (SafeEqDecl nameConst u0)
open Articles (Policy)
open UnseenValues (declared atLevel saying assumed)
open FamilyFormation.WrittenOut (noSorts)
open DeclaredFeatures (simpleAt)
open Files (Names)
open Lean4Lean (VLevel)

namespace StandardDirectory

noncomputable section

abbrev eqOnly : Library Symbol := [(0,ThreeFamilies.equality .v438)]
abbrev logical : Library Symbol := (1,ThreeFamilies.equivalence .v438) :: eqOnly
abbrev neOnly : Library Symbol := [(2,ThreeFamilies.existence .v438)]

theorem install_minimal (C : GuardedPremises.Interpretation Base) (p : Policy) :
    Allows C p eqOnly (StandardQuestions.quotient .v438) := by
  rw [StandardQuestions.quotient,QuotientAdmission.declareQuotient_published_iff]
  refine ⟨modeAt .v438 1 equalityFlags,simpleAt noSorts,?_⟩
  apply (PublicLicence.opened ThreeFamilies.M C eqOnly 0 [] (n := 1) (fun _ m => nomatch m) _).mpr
  exact ⟨_,List.mem_cons_self,by rw [StandardQuestions.eq_line]; constructor⟩

theorem propext_minimal (C : GuardedPremises.Interpretation Base) :
    Allows C .propext logical StandardQuestions.propext := by
  refine PropextAdmission.equalPropositions_of_published_eq_iff ThreeFamilies.M C (1 : Symbol) 0
    (ConstructorLookup.flag true) (modeAt .v438 0 dataRecord) (simpleAt noSorts)
    (modeAt .v438 0 equalityFlags) (simpleAt noSorts) ?_ ?_
  · rw [← StandardQuestions.iff_line]
    exact List.mem_cons_self
  · exact .tail _ List.mem_cons_self

theorem choice_minimal (C : GuardedPremises.Interpretation Base) :
    Allows C .choose neOnly StandardQuestions.choose := by
  refine ChoiceAdmission.choice_of_published_nonempty ThreeFamilies.M C (2 : Symbol)
    (modeAt .v438 1 propOnly) (simpleAt noSorts) ?_
  rw [← StandardQuestions.ne_line]
  exact List.mem_cons_self

variable {N : Type} {t : Theory} {f : Symbol → N} {old : Library N}

theorem Directory.safe (ok : Directory f old t) (installed : EqInstalled t.env) :
    SafeEqDecl t.env :=
  ok.equality_at (List.mem_map_of_mem (ok.eq_line installed))

variable [DecidableEq N] (M : Places N) (C : GuardedPremises.Interpretation (Names N)) (ok : Directory f old t)
include M ok

theorem installation (p : Policy) : Allows C p old (quotient f).scheme ↔ EqInstalled t.env := by
  constructor
  · intro yes
    obtain ⟨_,_,_,member,_⟩ := QuotientAdmission.declareQuotient_recovers_eq M C p (f 0) .v438 yes
    exact (eq_records (ok.eq.from_source member)).eqInstalled
  · intro installed
    obtain ⟨D⟩ := exists_interpretation Base
    refine LibraryRenaming.transport (f := f) ?_ D C (install_minimal D p)
    intro i S member
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
    exact ok.eq_line installed

theorem propositions : Allows C .propext old (NameTransport.move f StandardQuestions.propext) ↔
    EqInstalled t.env ∧ IffInstalled t.env := by
  constructor
  · intro yes
    obtain ⟨⟨_,_,_,_,a,_⟩,_,_,_,b,_⟩ :=
      PropextAdmission.equalPropositions_recovers_premises M C (f 1) (f 0) yes
    exact ⟨(eq_records (ok.eq.from_source b)).eqInstalled,iff_records (ok.iff.from_source a)⟩
  · rintro ⟨eq,iff⟩
    obtain ⟨D⟩ := exists_interpretation Base
    refine LibraryRenaming.transport (f := f) ?_ D C (propext_minimal D)
    intro i S member
    rcases List.mem_cons.mp member with hit | other
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
      exact ok.iff_line iff
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp other)
      exact ok.eq_line eq

theorem choice : Allows C .choose old (NameTransport.move f StandardQuestions.choose) ↔ NonemptyInstalled t.env := by
  constructor
  · intro yes
    obtain ⟨_,_,_,member,_⟩ := ChoiceAdmission.choice_recovers_nonempty M C (f 2) yes
    exact ne_records (ok.nonempty.from_source member)
  · intro installed
    obtain ⟨D⟩ := exists_interpretation Base
    refine LibraryRenaming.transport (f := f) ?_ D C (choice_minimal D)
    intro i S member
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
    exact ok.ne_line installed

abbrev sound (f : Symbol → N) :=
  NameTransport.move f (StandardQuestions.sound (QuotientAgreement.answer .v438 u0))

theorem classes (ordered : (old.map Prod.fst).Nodup) :
    Allows C .sound old (sound f) ↔ t.revision.Installed t.env := by
  constructor
  · intro yes
    have read := (QuotientAdmission.equalClasses_published_iff C old
      (QuotientMembers.soundType (atLevel (declared (nameConst (f 3))) u0) (declared (nameConst (f 0))) u0
        (QuotientAgreement.answer .v438 u0))).mp yes
    obtain ⟨_,_,_,_,_,shape,group,_⟩ := read
    obtain ⟨rfl,rfl,rfl,rfl⟩ := QuotientAdmission.soundType_inj shape
    have spine := QuotientAdmission.spine_one_eq M (f 3)
    obtain ⟨_,member,_⟩ := (PublicLicence.opened M C old (f 3) (n := 1)
      [VLevel.param 0] (List.forall_mem_singleton.mpr (by decide)) _).mp (spine.symm ▸ group)
    exact (ok.quotient_at member).2
  · intro installed
    exact (QuotientAdmission.equalClasses_for_published_quotient M C ordered (f 3)
      (declared (nameConst (f 0))) .v438 (ok.quot_line installed) _).mpr rfl

end
end StandardDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
