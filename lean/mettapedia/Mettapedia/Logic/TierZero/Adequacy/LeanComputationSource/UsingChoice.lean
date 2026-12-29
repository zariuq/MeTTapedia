module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardSession
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoricalContributions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Using a checked axiom in a sealed proof request

The proposition that every inhabited proposition holds is obtained
by instantiating the already issued choice constant at level zero.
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

namespace UsingChoice

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table equality
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head declared atLevel headSays const sameHead sameLevel convert sortAt prop zeroAt)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library Allows after)
open AppliedFamily (field appAt)
open QuotientAdmission (u0 nameConst)
open ThreeFamilies (Symbol M Base Host existence)
open StandardQuestions (choose beforeChoice)
open StandardSession (book Granted)
open QuotientAgreement (answer)
open Spec (Revision)
open Elimination (inside)
open StandardMembers (FromLib named called seen_nonempty)
open UnseenValues (saying assumed forAll proved)
open StandardAssumptions (zero one imp closed proposition Checks)
open ChoiceAdmission (choiceType)
open Articles (publishing Policy)
open Lean4Lean (VLevel)

noncomputable section

def context (v : Revision) : Library Symbol := (6,choose) :: beforeChoice v (answer v u0)

theorem prior (v : Revision) : after [] (book v (answer v u0)) = context v := rfl

variable {v : Revision} {old : Library Symbol} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}
    {l : T Base Ω level}

/-- The usable head is obtained by opening the *issued* assumption at
the selected universe, before applying it to any argument. -/
theorem instance_at (present : (6,choose) ∈ old) (wf : FromLib old ⟨Ω,hs,sameLevel l l⟩) :
    Checks old hs (const (called 6 l)) (choiceType (called 2 l) l) := by
  rw [choose,QuotientAdmission.publish_one_eq_forLevels] at present
  obtain ⟨same,atName⟩ := HeadIntroductions.seen (facts := hs) present
  have stated : FromLib old ⟨Ω,hs,headSays (called 6 l)
      (saying (choiceType (called 2 l) l) assumed)⟩ :=
    HeadInstantiation.sufficient (.step atName wf)
  exact HeadInstantiation.constant_step stated (HeadLevels.sufficient (.step same wf))

/-- The extra statement is a proposition about all propositions.
No new assumption is used to discharge its proof. -/
abbrev statement : T Base [] expr := choiceType (called 2 zero) zero
abbrev proofTerm : T Base [] expr := const (called 6 zero)
abbrev claim : Files.Says Symbol := forAll 0 (saying statement (proved proofTerm))

theorem level_zero : FromLib old ⟨Ω,hs,sameLevel zero zero⟩ :=
  SelectedSpine.reuse (small := []) (fun _ m => nomatch m) StandardFormation.level_zero

theorem formation (present : (2,existence v) ∈ old) :
    Checks old [] statement prop := by
  have low : FromLib old ⟨[],[],sameLevel (imp one (imp zero zero)) zero⟩ :=
    FieldSorting.same_level (B := Base) noParameters M [] (closed old) (U := 0)
      (hs := []) (by intro j h; cases h)
      (Spec.LevelInferences.equal_iff.mpr
        ⟨show (VLevel.imax (.succ .zero) (.imax .zero .zero)).WF 0 from by decide,
        show VLevel.zero.WF 0 from trivial,VLevel.equiv_def.mpr (fun _ => rfl)⟩)
  refine FieldSorting.change_level (closed old) low ?_
  refine ProductJudgment.derive (closed old) (u := one) (v := imp zero zero)
    (proposition _ _) ?_
  refine ProductJudgment.derive (closed old) (u := zero) (v := zero) ?_ ?_
  · exact ApplicationJudgment.derive (closed old) (seen_nonempty present level_zero)
      (LocalBinding.lookup List.mem_cons_self)
  · exact LocalBinding.lookup (List.mem_cons_of_mem _ List.mem_cons_self)

theorem use (F : Host) (p : Policy) (ne : (2,existence v) ∈ old) (ch : (6,choose) ∈ old) :
    Execution.Uses F p old claim := by
  obtain ⟨C⟩ := exists_interpretation Base
  apply ProgramSelection.uses M C F
  exact (Ordinary.proof_body C).mpr
    ⟨(Ordinary.from_iff C _).mp (formation ne),
      (Ordinary.from_iff C _).mp (instance_at ch level_zero)⟩

theorem required (F : Host) (p : Policy) (v : Revision) :
    Execution.Checks F p (context v) [.require claim] := by
  refine .require ?_ (use F p (v := v) ?_ List.mem_cons_self) .empty
  · intro c unseen
    change c ∉ ([6,5,4,3,2,1,0] : List Symbol) at unseen
    fin_cases c <;> exact (unseen (by decide +kernel)).elim
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem article {F : Host} {l : T Base (params 1) level} (approved : Granted F v l)
    (G : Host) :
    Execution.Checks G .sealed (context v) [.require claim] ∧
    Execution.Checks F .open [] (book v l ++ [.require claim]) := by
  have level := (StandardSession.granted_iff F v l).mp approved
  subst l
  exact ⟨required G .sealed v,RelativeSelection.splice M (old := []) List.nodup_nil
    approved.2 (required G .open v)⟩

open Spec (canonicalChoiceType canonicalNonemptyType NonemptyInstalled nonemptyName nonemptyIntroName
  choiceName constAllowed ConstInfo)
open StandardInstallation (choiceRecord)
open QuotientMembers (member)

abbrev judgment : Spec.Expr := canonicalChoiceType.instL [.zero]
abbrev proof : Spec.Expr := .const choiceName [.zero]
abbrev record (n : Lean.Name) := ConstInfo.thmInfo n 0 judgment proof

/-- Only the observations that this proof actually makes of the
source name directory and the level representation. -/
structure Reads (env : Scope Base []) : Prop where
  universeZero : env.universeAt .zero = zero
  nonempty : env.constantAt nonemptyName [.zero] = member (called 2 zero) first
  choice : env.constantAt choiceName [.zero] = called 6 zero

set_option smartUnfolding true

theorem spelling {env : Scope Base []} (ok : Reads env) :
    env.write judgment = some statement ∧ env.write proof = some proofTerm := by
  constructor
  · change env.write (.forallE (.sort .zero)
      (.forallE (.app (.const nonemptyName [.zero]) (.bvar 0)) (.bvar 1))) = some statement
    simp only [Scope.write,Scope.push,ok.universeZero,ok.nonempty]
    rfl
  · rw [proof,Scope.write,ok.choice]

/-- Redirect only the two external names in the term. The ordinary
interpreter of levels supplies the actual universe zero. -/
def namesAt (env : Scope Base []) : Scope Base [] :=
  { env with constantAt := fun c ls =>
      if c = nonemptyName then member (HeadLevels.spine env.universeAt 2 ls) first
      else if c = choiceName then HeadLevels.spine env.universeAt 6 ls
      else env.constantAt c ls }

theorem directory (env : Scope Base []) (scale : env.universeAt .zero = zero) :
    Reads (namesAt env) := by
  refine ⟨scale,?_,?_⟩
  · simp only [namesAt,ite_true,HeadLevels.spine,List.reverse_singleton,HeadLevels.fromOutside,scale]
  · simp only [namesAt,ite_eq_right (show choiceName ≠ nonemptyName from by simp [choiceName,nonemptyName]),
      ite_true,HeadLevels.spine,List.reverse_singleton,HeadLevels.fromOutside,scale]

variable {t : Revision.Theory}

theorem well_formed (ne : NonemptyInstalled t.env) :
    Revision.Derives t 0 .safe [] judgment judgment
      (.sort (.imax (.succ .zero) (.imax .zero .zero))) := by
  have found : t.visible.lookup nonemptyName =
      some (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
        [nonemptyName] [nonemptyIntroName] false false false) := by
    cases hv : t.revision <;> simp [Revision.Theory.visible,Revision.visible,hv,
      Spec.Env.hideProofs,ConstInfo.hideProof,ne.1]
  have z : VLevel.zero.WF 0 := by decide
  refine .forallEDF (.sortDF z z rfl) (.forallEDF ?_ ?_)
  · let ctx : List Spec.LocalDecl := [.cdecl (.sort .zero)]
    have family : Revision.Derives t 0 .safe ctx (.const nonemptyName [.zero])
        (.const nonemptyName [.zero]) (canonicalNonemptyType.instL [.zero]) :=
      Revision.Derives.constDF found (by simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial])
        (by simp [canonicalNonemptyType,Spec.Expr.LevelWF,VLevel.WF,ConstInfo.type,ConstInfo.uvars])
        (by simp [z]) (by simp [z]) rfl (.cons rfl .nil)
    have h : Revision.Derives t 0 .safe ctx (.bvar 0) (.bvar 0) (.sort .zero) :=
      Revision.Derives.bvar .zeroC
    exact Revision.Derives.appDF family h
  · exact Revision.Derives.bvar (.succ .zeroC)

theorem used (ch : t.env.lookup choiceName = some choiceRecord) :
    Revision.Derives t 0 .safe [] proof proof judgment := by
  have visible : t.visible.lookup choiceName = some choiceRecord := by
    cases hv : t.revision <;> simp [Revision.Theory.visible,Revision.visible,hv,
      Spec.Env.hideProofs,ch,choiceRecord,ConstInfo.hideProof]
  have z : VLevel.zero.WF 0 := by decide
  exact Revision.Derives.constDF visible
    (by simp [constAllowed,choiceRecord,ConstInfo.isUnsafe,ConstInfo.isPartial])
    ChoiceAdmission.choiceType_levelWF (by simp [z]) (by simp [z]) rfl (.cons rfl .nil)

theorem checked (n : Lean.Name) (ne : NonemptyInstalled t.env)
    (ch : t.env.lookup choiceName = some choiceRecord) :
    Revision.Single .standard t (record n) := by
  refine .proof ?_ ?_ (well_formed ne) (VLevel.equiv_def.mpr (fun _ => rfl)) (used ch)
  · change Spec.Expr.LevelWF 0 (.forallE (.sort .zero)
      (.forallE (.app (.const nonemptyName [.zero]) (.bvar 0)) (.bvar 1)))
    simp [Spec.Expr.LevelWF,VLevel.WF]
  · simp [Spec.Expr.LevelWF,VLevel.WF]

open StandardInstallation (finalTheory library assumptions)
open EarlierStandard (afterAssumptions withQuotient)

/-- The input expression and its proof refer to different positions of
the same library. Both terms have the claimed syntax and the reference
proof is accepted under the standard policy. -/
theorem revised (F G : Host) (n : Lean.Name) :
    let lines := book .v438 (answer .v438 u0)
    Execution.Checks F .open [] (lines ++ [.require claim]) ∧
    Execution.Checks G .sealed (context .v438) [.require claim] ∧
    Revision.History .standard finalTheory ∧
    Revision.Single .standard finalTheory (record n) ∧
    Revision.Derives finalTheory 0 .safe [] proof proof judgment := by
  have roles := (StandardSession.granted_iff F .v438 _).mpr rfl
  have run := article roles G
  obtain ⟨_,history,present,_⟩ := StandardSession.revised roles
  have installed : NonemptyInstalled finalTheory.env := by
    constructor
    all_goals
      apply present.read.mpr
      refine ⟨?_,rfl⟩
      repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  have ax : finalTheory.env.lookup choiceName = some choiceRecord := by
    exact present.read.mpr ⟨List.mem_cons_self,rfl⟩
  exact ⟨run.2,run.1,history,checked n installed ax,used ax⟩

theorem earlier (F G : Host) (n : Lean.Name) (pg : Spec.ProjGuardPolicy) :
    Execution.Checks F .open [] (book .v436 u0 ++ [.require claim]) ∧
    Execution.Checks G .sealed (context .v436) [.require claim] ∧
    Spec.TypedEnvExt true pg .standard (Spec.Env.empty,fun _ => False)
        (afterAssumptions,withQuotient) ∧
    Revision.Single .standard (.legacy pg afterAssumptions withQuotient) (record n) ∧
    Spec.TypedDefEq true pg afterAssumptions withQuotient 0 .safe [] proof proof judgment := by
  have roles := (StandardSession.granted_iff F .v436 _).mpr rfl
  have run := article roles G
  obtain ⟨_,history,_,_,_,_,installed⟩ := EarlierStandard.linked
    (StandardFormation.three F .v436) roles.1 pg (.refl _)
  have ax : afterAssumptions.lookup choiceName = some choiceRecord :=
    Spec.Env.lookup_extend_self _ _
  let base := Revision.Theory.legacy pg afterAssumptions withQuotient
  exact ⟨run.2,run.1,history,checked (t := base) n installed ax,
    Revision.Derives.legacy_iff.mp (used (t := base) ax)⟩

theorem missing (F : Host) (p : Policy) (v : Revision) :
    ¬ Execution.Checks F p (beforeChoice v (answer v u0)) [.require claim] := by
  intro h
  have inScope := (DeclarationOrder.scoped_steps h).1
  have openName := inScope 6 (by change (6 : Symbol) ∉ [5,4,3,2,1,0]; decide)
  cases openName

theorem sealed (F : Host) (v : Revision) : ¬ Execution.Uses F .sealed (context v)
    (forAll 0 (saying statement assumed)) := by
  obtain ⟨C⟩ := exists_interpretation Base
  intro granted
  exact Ordinary.no_sealed_assumption C
    ((ProgramSelection.admission_iff M C F (old := context v)
      (by change ([6,5,4,3,2,1,0] : List Symbol).Nodup; decide)).mp granted)

end

end UsingChoice
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
