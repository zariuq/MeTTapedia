module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NameTransport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Publishing the next theorem beyond the standard headers

The imported seven declarations use seven distinct symbols. An eighth
slot holds an actual theorem. Its statement names the type former of
the Nonempty group and its body uses the already installed axiom.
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

namespace PublishChoice

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open ThreeFamilies (Symbol M Base Host)
open UnseenValues (head declared atLevel const zeroAt saying proved)
open StandardSession (book Granted)
open QuotientAdmission (u0 nameConst)
open QuotientMembers (member)
open QuotientAgreement (answer)
open UsingChoice (context claim judgment proof record)
open DeclarationOrder (after)
open OriginalArticle (Steps)
open NameTransport (Across move relocate)
open Execution (Checks)
open _root_.Lean (Name)
open Spec (Revision ConstInfo choiceName nonemptyName)
open StandardInstallation (finalTheory library assumptions)
open EarlierStandard (afterAssumptions withQuotient)
open LeanDeclarations.Revised (Builds Admits)

noncomputable section

abbrev Slot := Fin 8
abbrev target := (7 : Slot)
abbrev names := Places.fin 8
abbrev includeOld : Symbol → Slot := Fin.castSucc
abbrev Receiver := RelativeArticle.Host Slot

def destination : Name := `Relay.inhabitedProp

def reference : Slot → Name
  | 0 => Spec.eqName
  | 1 => Spec.iffName
  | 2 => nonemptyName
  | 3 => Spec.quotName
  | 4 => Spec.propextName
  | 5 => Spec.quotSoundName
  | 6 => choiceName
  | _ => destination

theorem distinct : Function.Injective reference := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [reference,destination,Spec.eqName,Spec.iffName,nonemptyName,
    Spec.quotName,Spec.propextName,Spec.quotSoundName,choiceName]

/-- Every name used in the term must round-trip. A missing name cannot
pass the separate name condition of ArticleEncoding.Written. -/
def position (c : Name) : Slot :=
  if existsSlot : ∃ i, reference i = c then Classical.choose existsSlot else target

theorem retrieves (i : Slot) : position (reference i) = i := by
  have found : ∃ j, reference j = reference i := ⟨i,rfl⟩
  rw [position,dite_eq_left found]
  exact distinct (Classical.choose_spec found)

def env : ArticleEncoding.Vocabulary Slot := fun n =>
  let ordinary := LiteralSyntax.scope names n position (fun c => (position c,0)) 0 1
  { ordinary with constantAt := fun c ls =>
      if c = nonemptyName then member (ordinary.constantAt c ls) first
      else ordinary.constantAt c ls }

abbrev sent := move includeOld claim

abbrev carrier : T (Files.Names Slot) [] expr :=
  ChoiceAdmission.choiceType (atLevel (declared (nameConst 2)) (zeroAt noSorts)) (zeroAt noSorts)
abbrev term : T (Files.Names Slot) [] expr :=
  const (atLevel (declared (nameConst 6)) (zeroAt noSorts))

theorem stored :
    sent = LevelTransport.publish (n := 0) (saying carrier (proved term)) := by rfl

theorem read_ne : position nonemptyName = 2 := retrieves 2
theorem read_ch : position choiceName = 6 := retrieves 6

set_option smartUnfolding true in
theorem emitted : ArticleEncoding.Emits env position reference (record destination) sent := by
  rw [stored]
  refine .proof ⟨?_,?_,?_⟩ ⟨?_,?_,?_⟩
  · have eq : (env 0).constantAt nonemptyName [.zero] =
        member (atLevel (declared (nameConst 2)) (zeroAt noSorts)) first := by
      change (if nonemptyName = nonemptyName then
        member (HeadLevels.spine (LevelFacts.read names 0) (position nonemptyName) [.zero]) first
        else HeadLevels.spine (LevelFacts.read names 0) (position nonemptyName) [.zero]) = _
      rw [ite_eq_left rfl,read_ne]
      rfl
    change (env 0).write (.forallE (.sort .zero)
      (.forallE (.app (.const nonemptyName [.zero]) (.bvar 0)) (.bvar 1))) = some carrier
    simp only [Scope.write,Scope.push,eq]
    rfl
  · change Spec.Expr.LevelWF 0 (.forallE (.sort .zero)
      (.forallE (.app (.const nonemptyName [.zero]) (.bvar 0)) (.bvar 1)))
    simp [Spec.Expr.LevelWF,Lean4Lean.VLevel.WF]
  · exact ⟨trivial,⟨⟨congrArg reference read_ne,trivial⟩,trivial⟩⟩
  · change (env 0).write (.const choiceName [.zero]) = some term
    rw [Scope.write]
    change some (const (if choiceName = nonemptyName then
      member (HeadLevels.spine (LevelFacts.read names 0) (position choiceName) [.zero]) first
      else HeadLevels.spine (LevelFacts.read names 0) (position choiceName) [.zero])) = _
    rw [ite_eq_right (show choiceName ≠ nonemptyName by simp [choiceName,nonemptyName]),read_ch]
    rfl
  · simp [Spec.Expr.LevelWF,Lean4Lean.VLevel.WF]
  · change reference (position choiceName) = choiceName
    rw [read_ch]
    rfl

theorem free (i : Symbol) : includeOld i ≠ target := by
  intro heq
  have large : i.val = 7 := congrArg Fin.val heq
  exact (Nat.ne_of_lt i.isLt) large

theorem issue (F : Host) (G : Receiver) (v : Revision) :
    let lines := book v (answer v u0)
    ∃ renamed : Steps Slot .open, Across includeOld lines renamed ∧
      Checks G .open [] (renamed ++ [.publish target sent]) ∧
      after [] (renamed ++ [.publish target sent]) =
        (target,sent) :: relocate includeOld (context v) ∧
      Checks G .sealed (relocate includeOld (context v)) [.publish target sent] := by
  have one : Function.Injective includeOld := fun _ _ h => Fin.ext (congrArg (fun x : Slot => x.val) h)
  obtain ⟨parts,labels,run,final⟩ := NameTransport.fresh_result M names one G
    (StandardSession.runs F v) (UsingChoice.required F .open v) target free
  refine ⟨parts,labels,run,final,?_⟩
  have ordered : ((context v).map Prod.fst).Nodup := by
    change ([6,5,4,3,2,1,0] : List Symbol).Nodup
    decide
  apply (NameTransport.name_result M names one G ordered
    (UsingChoice.required F .sealed v) (List.Subset.refl _) target).mpr
  rw [NameTransport.names]
  intro hit
  obtain ⟨i,_,eq⟩ := List.mem_map.mp hit
  exact free i eq

abbrev receipt := record destination
abbrev prior := library ThreeFamilies.groups assumptions
abbrev next := finalTheory.append [receipt]

theorem unreserved : Spec.isQuotFamily receipt.name = false := by
  rw [Spec.Check.isQuotFamily_eq]
  decide +kernel

/-- The extra slot is free among all the published names, including
the constants made by the recursors and the quotient package. -/
theorem vacant (F : Host) : finalTheory.env.lookup receipt.name = none := by
  have exactLib := (StandardInstallation.scheduled
    (StandardFormation.three F .v438) (.refl _) (.refl _)).1.exact_library.2
  exact exactLib.unused_iff.mp (by decide +kernel)

theorem vacant_earlier : afterAssumptions.lookup receipt.name = none := by
  let entries := Spec.Block.blockInfos Spec.eqDecl false ++
    Spec.Block.blockInfos Spec.StdAxioms.iffDecl false ++
    Spec.Block.blockInfos Spec.CheckDeclControls.nonemptyDecl false ++
    Revision.v436.quotientConstants ++
    [StandardInstallation.propRecord,
      .axiomInfo Spec.quotSoundName 1 Revision.v436.soundType false,
      StandardInstallation.choiceRecord]
  have miss : receipt.name ∉ entries.map ConstInfo.name := by
    change destination ∉ [Spec.eqName,Spec.eqReflName,Lean4Lean.recName Spec.eqName,
      Spec.iffName,Spec.iffIntroName,Lean4Lean.recName Spec.iffName,nonemptyName,
      Spec.nonemptyIntroName,Lean4Lean.recName nonemptyName,Spec.quotName,Spec.quotMkName,
      Spec.quotLiftName,Spec.quotIndName,Spec.propextName,Spec.quotSoundName,Spec.choiceName]
    simp [destination,Spec.eqName,Spec.eqReflName,Spec.iffName,Spec.iffIntroName,
      nonemptyName,Spec.nonemptyIntroName,Lean4Lean.recName,Spec.quotName,Spec.quotMkName,
      Spec.quotLiftName,Spec.quotIndName,Spec.propextName,Spec.quotSoundName,Spec.choiceName]
  exact Spec.Env.lookup_foldl_extend_of_not_mem (E := .empty) (added := entries) miss

theorem revised (F : Host) :
    Builds .standard next (prior.publish finalTheory (.constant receipt)) ∧
    next.env.lookup destination = some receipt ∧
    ¬ Admits .standard next (.constant receipt) := by
  have priorOK := (StandardInstallation.scheduled (StandardFormation.three F .v438)
    (.refl _) (.refl _)).1
  obtain ⟨_,_,_,line,_⟩ := UsingChoice.revised F F destination
  have ok : Admits .standard finalTheory (.constant receipt) :=
    LeanDeclarations.Revised.constant_iff.mpr ⟨vacant F,unreserved,line⟩
  have read : next.env.lookup receipt.name = some receipt := Spec.Env.lookup_extend_self _ _
  refine ⟨priorOK.add ok,read,?_⟩
  intro twice
  cases read.symm.trans (LeanDeclarations.Revised.constant_iff.mp twice).1

theorem earlier (F : Host) (pg : Spec.ProjGuardPolicy) :
    Spec.TypedEnvExt true pg .standard (Spec.Env.empty,fun _ => False)
        (afterAssumptions.extend receipt,withQuotient) ∧
    (afterAssumptions.extend receipt).lookup destination = some receipt := by
  obtain ⟨_,_,history,line,_⟩ := UsingChoice.earlier F F destination pg
  have step := Spec.OrdinaryHistory.legacy_step vacant_earlier unreserved line
  exact ⟨.step history step,Spec.Env.lookup_extend_self _ _⟩

theorem duplicate (G : Receiver) (v : Revision) :
    ¬ Checks G .sealed ((target,sent) :: relocate includeOld (context v)) [.publish target sent] := by
  intro again
  exact (DeclarationOrder.scoped_steps again).1.1 List.mem_cons_self

/-- One authored request, one pair of terms and one assigned name
produce an actual eighth publication. The two hosts and the earlier
projection guard can be chosen independently. -/
theorem published (F : Host) (G : Receiver) (release : Spec.Release)
    (pg : Spec.ProjGuardPolicy) :
    let v := release.revision
    let lines := book v (answer v u0)
    Granted F v (answer v u0) ∧
    ArticleEncoding.Emits env position reference receipt sent ∧ reference target = receipt.name ∧
    (∃ parts : Steps Slot .open, Across includeOld lines parts ∧
      Checks G .open [] (parts ++ [.publish target sent])) ∧
    Checks G .sealed (relocate includeOld (context v)) [.publish target sent] ∧
    (v = .v438 → Revision.History .standard next ∧
      next.env.lookup (reference target) = some receipt) ∧
    (v = .v436 → Spec.TypedEnvExt true pg .standard (Spec.Env.empty,fun _ => False)
      (afterAssumptions.extend receipt,withQuotient) ∧
      (afterAssumptions.extend receipt).lookup (reference target) = some receipt) := by
  obtain ⟨parts,labels,run,_,last⟩ := issue F G release.revision
  obtain ⟨built,seen,_⟩ := revised F
  exact ⟨(StandardSession.editions F release).1,emitted,rfl,⟨_,labels,run⟩,last,
    fun _ => ⟨built.exact_library.1,seen⟩,fun _ => earlier F pg⟩

end

end PublishChoice
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
