module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardQuestions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Installed signatures and quotient activation from the source articles

Read the signatures from the exact published library and use it to settle the remaining negative name observations.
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

namespace StandardInstallation

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open ThreeFamilies (Symbol M Base Host Checked)
open StandardQuestions (groups quotient propext sound choose beforeSound beforeChoice Roles)
open CanonicalGroupReplay (iffNew nonemptyNew tAll)
open LeanDeclarations.Revised (Admits Builds Library collect)
open QuotientAdmission (SafeEqDecl u0)
open PolicyCorrespondence (PolicyLe specPolicyOf)
open Spec (Revision AxiomPolicy ConstInfo NonemptyInstalled IffInstalled Env)
open Spec (eqName eqReflName iffName iffIntroName nonemptyName nonemptyIntroName)
open Spec (propextName quotSoundName choiceName)
open _root_.Lean (Name)

noncomputable section

def baseLib : Library := collect .empty Library.empty ThreeFamilies.groups.flatten

theorem labels : baseLib.entries.map ConstInfo.name =
    [nonemptyName,nonemptyIntroName,Lean4Lean.recName nonemptyName,
     iffName,iffIntroName,Lean4Lean.recName iffName,eqName,eqReflName,Lean4Lean.recName eqName] := rfl

variable {F : Host} (checked : Checked F .v438)

include checked in
theorem exact_base : baseLib.Exact tAll := (ThreeFamilies.canonical checked).exact_library.2

include checked in
theorem signatures : SafeEqDecl tAll.env ∧ IffInstalled tAll.env ∧ NonemptyInstalled tAll.env := by
  have found := exact_base checked
  refine ⟨⟨2,1,0,[eqName],eqReflName,false,false,?_,
    .ctorInfo eqReflName 1 Spec.canonicalEqReflType eqName 0 2 0 false,?_,Nat.zero_lt_one,rfl⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    apply found.read.mpr
    refine ⟨?_,rfl⟩
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

def availableNames : List Name :=
  [Spec.quotName,Spec.quotMkName,Spec.quotLiftName,Spec.quotIndName,propextName,quotSoundName,choiceName]

theorem disjoint : List.Disjoint availableNames (baseLib.entries.map ConstInfo.name) := by
  rw [labels]
  simp [availableNames,Spec.quotName,Spec.quotMkName,Spec.quotLiftName,
    Spec.quotIndName,propextName,quotSoundName,choiceName,eqName,eqReflName,iffName,iffIntroName,
    nonemptyName,nonemptyIntroName,Lean4Lean.recName]

include checked in
theorem absent {n : Name} (requested : n ∈ availableNames) : tAll.env.lookup n = none := by
  cases h : tAll.env.lookup n with
  | none => rfl
  | some c =>
    obtain ⟨mem,rfl⟩ := (exact_base checked).read.mp h
    exact (disjoint requested (List.mem_map_of_mem mem)).elim

include checked in
theorem group_free : ∀ ci ∈ tAll.revision.quotientConstants, tAll.env.lookup ci.name = none := by
  rw [Revision.fresh_iff]
  intro c hit
  apply absent checked
  have m : c.name ∈ Spec.quotInfos.map ConstInfo.name := List.mem_map_of_mem hit
  exact List.mem_append_left [propextName,quotSoundName,choiceName] m

def extended := Revision.addQuotient tAll

include checked in
theorem install :
    Admits .standard tAll .quotient ∧ extended.revision.Installed extended.env ∧
    extended.equations Spec.quotEqn := by
  have ok := (ThreeFamilies.canonical checked).exact_library.1.valid
  obtain ⟨ready,h,_,law,_,_,computes⟩ :=
    QuotientAdmission.quotient_step_v438 ok (signatures checked).1 rfl (group_free checked)
  exact ⟨LeanDeclarations.Revised.quotient_iff.mpr ⟨ready,law⟩,h,computes⟩

include checked in
theorem remaining {n : Name} (name : n ∈ [propextName,quotSoundName,choiceName]) :
    extended.env.lookup n = none := by
  have spare : List.Disjoint [propextName,quotSoundName,choiceName]
      (tAll.revision.quotientConstants.map ConstInfo.name) := by
    change List.Disjoint _ [Spec.quotName,Spec.quotMkName,Spec.quotLiftName,Spec.quotIndName]
    simp [Spec.quotName,Spec.quotMkName,Spec.quotLiftName,Spec.quotIndName,
      propextName,quotSoundName,choiceName]
  change (tAll.revision.quotientConstants.foldl Env.extend tAll.env).lookup n = none
  rw [Env.lookup_foldl_extend_of_not_mem (spare name)]
  exact absent checked (List.mem_append_right
    [Spec.quotName,Spec.quotMkName,Spec.quotLiftName,Spec.quotIndName] name)


open Spec.Revision.Core (Event result)
open Articles (Policy)
open Ordinary (params)
open IndependentFamilies (IndependentAt)

def propRecord := ConstInfo.axiomInfo propextName 0 Spec.canonicalPropextType false
def soundRecord := ConstInfo.axiomInfo quotSoundName 1 Revision.v438.soundType false
def choiceRecord := ConstInfo.axiomInfo choiceName 1 Spec.canonicalChoiceType false

def assumptions : List Event := [.constant propRecord,.constant soundRecord,.constant choiceRecord]

theorem standard_role (q : Policy) (member : q ∈ [Policy.propext,Policy.sound,Policy.choose]) :
    PolicyLe (specPolicyOf q) .standard :=
  (PolicyCorrespondence.specPolicyOf_le_sessionPolicyOf member).trans
    PolicyCorrespondence.standard_equiv_sessionPolicyOf.1

theorem permissions {l : T Base (params 1) level}
    (roles : Roles F .v438 l) :
    Spec.axiomAllowed .standard propextName false ∧
    Spec.axiomAllowed .standard quotSoundName false ∧
    Spec.axiomAllowed .standard choiceName false := by
  obtain ⟨C⟩ := exists_interpretation Base
  have p := PolicyCorrespondence.derived_perm_propext C
    ((ProgramSelection.admission_iff M C F (old := (3,quotient .v438)::groups .v438)
      (by change ([3,2,1,0] : List Symbol).Nodup; decide +kernel)).mp roles.props)
  have s := PolicyCorrespondence.derived_perm_sound C
    ((ProgramSelection.admission_iff M C F (old := beforeSound .v438)
      (by change ([4,3,2,1,0] : List Symbol).Nodup; decide +kernel)).mp roles.classes)
  have c := PolicyCorrespondence.derived_perm_choice C
    ((ProgramSelection.admission_iff M C F (old := beforeChoice .v438 l)
      (by change ([5,4,3,2,1,0] : List Symbol).Nodup; decide +kernel)).mp roles.values)
  exact ⟨p.2.2 (standard_role .propext (by simp)),s.2.2 (standard_role .sound (by simp)),
    c.2.2 (standard_role .choose (by simp))⟩

include checked in
theorem independent {l : T Base (params 1) level} (roles : Roles F .v438 l) :
    IndependentAt .standard extended assumptions := by
  obtain ⟨eq,iff,ne⟩ := signatures checked
  obtain ⟨allowsP,allowsS,allowsC⟩ := permissions roles
  have previous := (ThreeFamilies.canonical checked).exact_library.1.valid
  obtain ⟨more,next⟩ := (install checked).1.step.preserves previous
  have freshP := remaining checked (n := propextName) List.mem_cons_self
  have freshS := remaining checked (n := quotSoundName) (List.mem_cons_of_mem _ List.mem_cons_self)
  have freshC := remaining checked (n := choiceName)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have props : Admits .standard extended (.constant propRecord) :=
    LeanDeclarations.Revised.constant_iff.mpr ⟨freshP,allowsP.1,
      (PropextAdmission.propext_step_v438 next (eq.mono more.names)
        ⟨more.names.lookup iff.1,more.names.lookup iff.2⟩ freshP allowsP).1⟩
  have soundness : Admits .standard extended (.constant soundRecord) :=
    LeanDeclarations.Revised.constant_iff.mpr ⟨freshS,allowsS.1,
      (QuotientAdmission.quotSound_step_v438 previous eq rfl (group_free checked) freshS allowsS).1⟩
  have choice : Admits .standard extended (.constant choiceRecord) :=
    LeanDeclarations.Revised.constant_iff.mpr ⟨freshC,allowsC.1,
      (ChoiceAdmission.choice_step_v438 next
        ⟨more.names.lookup ne.1,more.names.lookup ne.2⟩ freshC allowsC).1⟩
  constructor
  · change [propextName,quotSoundName,choiceName].Nodup
    simp [propextName,quotSoundName,choiceName]
  · simp only [assumptions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨props,soundness,choice⟩

def finalTheory := result extended assumptions

def library (Y : List (List Event)) (xs : List Event) : Library :=
  let earlier := collect .empty Library.empty Y.flatten
  collect extended (earlier.publish tAll .quotient) xs

include checked in
/-- The order may change independently on each side of the quotient
barrier. The source permissions are read on the original sequence.
The reference signatures and rules are unchanged by rescheduling. -/
theorem scheduled {Y : List (List Event)} {xs : List Event}
    (dataOrder : ThreeFamilies.groups.Perm Y) (axiomOrder : assumptions.Perm xs) :
    Builds .standard finalTheory (library Y xs) ∧ result extended xs = finalTheory := by
  have initial := (ThreeFamilies.parallel checked dataOrder).1
  have start := initial.add (install checked).1
  have valid : extended.Valid := start.exact_library.1.valid
  have ready := independent checked (StandardQuestions.roles F .v438)
  have done := (IndependentFamilies.serial valid (ready.permute axiomOrder)).builds start
  have same := FamilySchedules.all_orders valid ready axiomOrder
  refine ⟨?_,same.symm⟩
  rw [finalTheory,same]
  exact done

include checked in
theorem history :
    Revision.History .standard finalTheory ∧
    (library ThreeFamilies.groups assumptions).Exact finalTheory ∧
    finalTheory.equations Spec.quotEqn := by
  have full := (scheduled checked (.refl _) (.refl _)).1.exact_library
  have valid := ((install checked).1.step.preserves
    (ThreeFamilies.canonical checked).exact_library.1.valid).2
  have later := (IndependentFamilies.serial valid
    (independent checked (StandardQuestions.roles F .v438))).grows valid
  exact ⟨full.1,full.2,later.1.laws (install checked).2.2⟩

end

end StandardInstallation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
