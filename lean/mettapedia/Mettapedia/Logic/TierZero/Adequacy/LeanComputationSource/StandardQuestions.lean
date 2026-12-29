module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ThreeFamilies
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Checking the standard questions against one ordered prefix

The three families occupy the first three slots. The quotient has to precede its soundness axiom. Both editions use these positions and compute different permitted answer levels.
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

namespace StandardQuestions

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table equality
open CodedDerivations
open ThreeFamilies (Symbol M Base Host equality existence equivalence equalityFlags modeAt)
open Files (Names)
open Ordinary (params)
open DeclarationOrder (Library Allows)
open UnseenValues (saying assumed declared atLevel zeroAt)
open QuotientAdmission (u0 nameConst eqBlock eqScheme)
open QuotientMembers (quotientScheme soundType)
open ChoiceAdmission (choiceType nonemptyScheme)
open PropextAdmission (propextType iffScheme)
open DeclaredFeatures (simpleAt)
open Spec (Revision)
open Spec.Revision.Controls (dataRecord propOnly)

noncomputable section

abbrev Sentence := Files.Says Symbol

/-- All indices are local positions in this article. -/
def groups (v : Revision) : Library Symbol := [(2,existence v),(1,equivalence v),(0,equality v)]

def quotient (v : Revision) : Sentence :=
  LevelTransport.publish (quotientScheme (declared (nameConst 0)) u0 v)

def propext : Sentence :=
  LevelTransport.publish (n := 0)
    (saying (propextType (declared (nameConst 1))
      (atLevel (declared (nameConst 0)) (Elimination.oneAt noSorts))) assumed)

def sound (l : T Base (params 1) level) : Sentence :=
  LevelTransport.publish
    (saying (soundType (atLevel (declared (nameConst 3)) u0) (declared (nameConst 0)) u0 l) assumed)

def choose : Sentence :=
  LevelTransport.publish (saying (choiceType (atLevel (declared (nameConst 2)) u0) u0) assumed)

def beforeSound (v : Revision) : Library Symbol := (4,propext) :: (3,quotient v) :: groups v

def beforeChoice (v : Revision) (l : T Base (params 1) level) : Library Symbol :=
  (5,sound l)::beforeSound v

variable (F : Host) (v : Revision)

theorem eq_line : equality v = eqScheme (modeAt v 0 equalityFlags) (simpleAt noSorts) := by
  cases v
  · exact QuotientAdmission.eqHeader_block_eq_scheme (modeAt .v436 0 equalityFlags) (simpleAt noSorts)
  · exact QuotientAdmission.eqHeader_block_eq_scheme (modeAt .v438 0 equalityFlags) (simpleAt noSorts)

theorem iff_line : equivalence v =
    LevelTransport.publish (n := 0) (iffScheme (ConstructorLookup.flag true)
      (modeAt v 0 dataRecord) (simpleAt noSorts)) := by
  rw [PropextAdmission.publish_zero_eq_self]
  exact PropextAdmission.iffHeader_block_eq_scheme true _ _

theorem ne_line : existence v =
    LevelTransport.publish (nonemptyScheme u0 (modeAt v 1 propOnly) (simpleAt noSorts)) :=
  ChoiceAdmission.nonemptyHeader_block_eq_scheme _ _

theorem propext_use : Execution.Uses F .propext ((3,quotient v)::groups v) propext := by
  obtain ⟨C⟩ := exists_interpretation Base
  apply ProgramSelection.uses M C F
  refine PropextAdmission.equalPropositions_of_published_eq_iff M C (1 : Symbol) 0
    (ConstructorLookup.flag true) (modeAt v 0 dataRecord) (simpleAt noSorts)
    (modeAt v 0 equalityFlags) (simpleAt noSorts) ?_ ?_
  · rw [← iff_line]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · cases v <;> exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem choice_use (l : T Base (params 1) level) :
    Execution.Uses F .choose (beforeChoice v l) choose := by
  obtain ⟨C⟩ := exists_interpretation Base
  apply ProgramSelection.uses M C F
  refine ChoiceAdmission.choice_of_published_nonempty M C (2 : Symbol) (modeAt v 1 propOnly)
    (simpleAt noSorts) ?_
  rw [← ne_line]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem sound_iff (l : T Base (params 1) level) :
    Execution.Uses F .sound (beforeSound v) (sound l) ↔ l = QuotientAgreement.answer v u0 := by
  obtain ⟨C⟩ := exists_interpretation Base
  have order : ((beforeSound v).map Prod.fst).Nodup := by
    change ([4,3,2,1,0] : List Symbol).Nodup
    decide +kernel
  rw [ProgramSelection.admission_iff M C F order]
  exact QuotientAdmission.equalClasses_for_published_quotient M C order 3
    (declared (nameConst 0)) v (List.mem_cons_of_mem _ List.mem_cons_self) l

theorem quotient_use : Execution.Uses F .sealed (groups v) (quotient v) := by
  obtain ⟨C⟩ := exists_interpretation Base
  apply ProgramSelection.uses M C F
  rw [quotient,QuotientAdmission.declareQuotient_published_iff]
  refine ⟨modeAt v 1 equalityFlags,simpleAt noSorts,?_⟩
  apply (PublicLicence.opened M C (groups v) 0 [] (n := 1) (fun _ m => nomatch m) _).mpr
  exact ⟨equality v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),by
    rw [eq_line]; cases v <;> constructor⟩


/-- The permission checks in their actual order. The statement of
the soundness axiom still has a free answer level. -/
structure Roles (F : Host) (v : Revision) (l : T Base (params 1) level) : Prop where
  quot : Execution.Uses F .sealed (groups v) (quotient v)
  props : Execution.Uses F .propext ((3,quotient v) :: groups v) propext
  classes : Execution.Uses F .sound (beforeSound v) (sound l)
  values : Execution.Uses F .choose (beforeChoice v l) choose

theorem roles_iff (l : T Base (params 1) level) :
    Roles F v l ↔ l = QuotientAgreement.answer v u0 :=
  ⟨fun h => (sound_iff F v l).mp h.classes,
    fun same => ⟨quotient_use F v,propext_use F v,(sound_iff F v l).mpr same,choice_use F v l⟩⟩

theorem roles : Roles F v (QuotientAgreement.answer v u0) :=
  (roles_iff F v _).mpr rfl

theorem edition_changed :
    ¬ Roles F .v436 (QuotientAgreement.answer .v438 u0) ∧
    ¬ Roles F .v438 (QuotientAgreement.answer .v436 u0) := by
  rw [roles_iff,roles_iff]
  exact ⟨by nofun,by nofun⟩

theorem missing_eq : ¬ Execution.Uses F .sealed [] (quotient v) := by
  intro candidate
  obtain ⟨C⟩ := exists_interpretation Base
  have yes := (ProgramSelection.admission_iff M C F (old := []) List.nodup_nil).mp candidate
  obtain ⟨_,_,_,m,_⟩ :=
    QuotientAdmission.declareQuotient_recovers_eq M C .sealed (0 : Symbol) v yes
  cases m

theorem missing_iff : ¬ Execution.Uses F .propext [(0,equality v)] propext := by
  intro candidate
  obtain ⟨C⟩ := exists_interpretation Base
  have yes := (ProgramSelection.admission_iff M C F (old := [(0,equality v)]) (List.nodup_singleton _)).mp candidate
  obtain ⟨_,_,_,_,m,_⟩ :=
    (PropextAdmission.equalPropositions_recovers_premises M C (1 : Symbol) 0 yes).1
  have bad : (1 : Symbol) = 0 := (Prod.mk.inj (List.mem_singleton.mp m)).1
  exact (by decide : (1 : Symbol) ≠ 0) bad

theorem missing_nonempty : ¬ Execution.Uses F .choose [(0,equality v)] choose := by
  intro candidate
  obtain ⟨C⟩ := exists_interpretation Base
  have yes := (ProgramSelection.admission_iff M C F (old := [(0,equality v)]) (List.nodup_singleton _)).mp candidate
  obtain ⟨_,_,_,m,_⟩ := ChoiceAdmission.choice_recovers_nonempty M C (2 : Symbol) yes
  have bad : (2 : Symbol) = 0 := (Prod.mk.inj (List.mem_singleton.mp m)).1
  exact (by decide : (2 : Symbol) ≠ 0) bad

end

end StandardQuestions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
