module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedHistory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublishedAddition
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Natural numbers and a definition in one mixed derivation

The type former is the only name available in the temporary library.
Both constructors are checked there. The public recursor and its
equations become available to the definition of addition only after
the whole inductive group has been published.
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
open Articles (Terms Judged J image Policy publishing)
open UnseenValues (expr level head sortAt convert saying primitive headSays sameHead declared)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Revision ConstInfo AxiomPolicy natDecl natInductInfo natName natZeroName natSuccName)
open Spec.Revision (Theory History Grows)
open Spec.Revision.Core (Event result)
open Spec.Revision.HistoryControls (largeNat)
open Spec.NatLitArith (natE binTy)
open Spec.CheckControls (addVal)
open Files (Names Issued)
open DeclarationOrder (Library Allows after)
open MixedAnswers (Observation)
open LevelTransport (publish)
open _root_.Lean (Name)
open LeanDeclarations.Revised (Admits Builds collect)
open OriginalArticle (Steps)
open Execution (Checks)
open FieldIndices (Scope)
open ThreeFamilies (Symbol M Base Host env)
open NaturalPublication (line oneLevel header family)
open NaturalEquations (scope library theory)
open IndependentWitnesses (Piece)
open MixedFamily (Questions)
open MixedHistory (Plan Decision)
open Lean4Lean (VLevel)

namespace NaturalHistory

noncomputable section

abbrev one : VLevel := .succ .zero
abbrev carrier := Spec.Expr.sort one
abbrev seed : T Base [] expr := sortAt noSorts oneLevel
abbrev slot : T Base [] head := declared (QuotientAdmission.nameConst 0)

def pending : Library Symbol := [(0,publish (n := 0) (saying seed primitive))]
abbrev interim := Theory.empty.append (Spec.Block.typeInfos natDecl false)

theorem initial : Piece M [] .empty 0 .safe (env 0) [] [] carrier carrier (.sort (.succ one)) :=
  .sort (by trivial) (by trivial) rfl rfl
    (MixedAnswers.observe M (small := []) List.nodup_nil (fun _ x => x) NaturalPublication.one)

theorem at_header {Ω : List (Ty H Empty)} {facts : Facts Judged Base Ω}
    {Γ : List Spec.LocalDecl} {dst : Scope Base Ω}
    (called : dst.constantAt natName [] = declared (QuotientAdmission.nameConst 0))
    (height : dst.universeAt one = oneLevel) :
    Piece M pending interim 0 .safe dst facts Γ natE natE carrier := by
  have found : ((0 : Symbol),saying seed primitive) ∈ pending := by
    rw [pending,PropextAdmission.publish_zero_eq_self]
    exact List.mem_cons_self
  obtain ⟨same,seen⟩ := HeadIntroductions.seen (Ω := Ω) (facts := facts) found
  have ordered : (pending.map Prod.fst).Nodup := by simp [pending]
  refine .imported (ci := natInductInfo)
    ⟨?_,⟨by nofun,by nofun⟩,by trivial,by simp,by simp,rfl,.nil⟩ ?_
  · change (Spec.Env.empty.extend natInductInfo).hideProofs.lookup natName = some natInductInfo
    exact Spec.Env.lookup_hideProofs (Spec.Env.lookup_extend_self _ _)
  · refine ⟨sortAt noSorts oneLevel,primitive,?_,?_,?_⟩
    · change dst.write carrier = _
      rw [carrier,Scope.write,height]
    · rw [called]
      exact MixedAnswers.observe M ordered (fun _ x => x) seen
    · rw [called]
      exact MixedAnswers.observe M ordered (fun _ x => x) same

theorem typeOf : Questions M pending interim env 0 [] natE natE carrier :=
  ⟨[],env 0,[],.start (fun _ => rfl),at_header rfl rfl⟩

theorem stepType : Questions M pending interim env 0 [] (.forallE natE natE) (.forallE natE natE)
    (.sort (.imax one one)) :=
  ⟨[],env 0,[],.start (fun _ => rfl),.product (d := UnseenValues.const slot)
    (u := one) (v := one) rfl rfl (at_header rfl rfl) (at_header rfl rfl)⟩

theorem questions : Revision.Layout.Formation .v438 (Questions M [] .empty env)
    (Revision.Available .empty .safe) (Questions M pending interim env) natDecl := by
  rw [Revision.Layout.Formation.ordinary _ (by decide +kernel)]
  refine ⟨by decide +kernel,(fun _ m => nomatch m),trivial,?_,?_⟩
  · intro ty m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨by trivial,rfl,trivial,_,[],env 0,[],.start (fun _ => rfl),initial⟩
  · intro p m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨trivial,trivial,(fun _ h => nomatch h),trivial,_,typeOf⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨⟨⟨by trivial,typeOf,.inr (by decide +kernel),by decide +kernel,trivial,trivial,
        (fun _ h => nomatch h),(fun _ h => nomatch h),typeOf⟩,trivial⟩,
        trivial,(fun _ h => nomatch h),trivial,_,stepType⟩

theorem shape : largeNat.Matches .v438 :=
  ⟨rfl,⟨{Revision.HistoryControls.plain with large := true},[],rfl,
    Spec.Features.decideBlock_iff.mp Revision.Controls.nat_permissions.1,rfl⟩⟩

def proposal : MixedFamily.Input M [] .empty largeNat where
  before := env
  during := env
  temporary := pending
  temporaryNames := by simp [pending]
  temporaryTypes := .cons ⟨rfl,⟨seed,rfl,rfl⟩,fun _ => rfl⟩ .nil
  safe := rfl
  shape := shape
  inherited := Spec.FamilyBasis.inherited shape (by decide +kernel)
  fresh := by intro _ _; rfl
  distinct := Spec.nat_names_nodup
  reserved := by
    intro ci mem
    have name := List.mem_map_of_mem (f := ConstInfo.name) mem
    change ci.name ∈ [natName,natZeroName,natSuccName,Lean4Lean.recName natName] at name
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at name
    rcases name with eq | eq | eq | eq <;> rw [eq,Spec.Check.isQuotFamily_eq] <;> decide +kernel
  layout := .ordinary (by decide +kernel) (by decide +kernel) (by decide +kernel)
  questions := questions
  external := FamilyControls.nat_names
  levels := rfl
  body := InductiveFiles.body header [family]
  printed := rfl
  first := natDecl.types[0]'(by decide)
  firstAt := rfl
  flags := {Revision.HistoryControls.plain with large := true}
  read := rfl

theorem proposed : proposal.line = line .large :=
  (PropextAdmission.publish_zero_eq_self (N := Symbol) _).trans rfl

theorem decisions : proposal.Decisions := by
  obtain ⟨C⟩ := exists_interpretation Base
  have verified := (InductiveFiles.checks_iff C (p := .sealed) _ _ _ _ _).mpr
    (NaturalPublication.checks .large)
  obtain ⟨formed,eliminates,_⟩ := (InductiveFiles.allows_iff C _ _ _ _).mp verified
  exact ⟨MixedAnswers.observe M (small := []) List.nodup_nil (fun _ x => x) formed,
    MixedAnswers.observe M (small := []) List.nodup_nil (fun _ x => x) eliminates⟩

def refer : Symbol → Name
  | 0 => natName
  | 1 => `Nat.add
  | 2 => `Nat.sum
  | 3 => `Box
  | 4 => `otherPlus
  | 5 => `Box.sum
  | 6 => `Box.duplicate

def addition : ConstInfo := .defnInfo `Nat.add 0 (binTy natE) addVal .safe
def events := [Event.family largeNat,.constant addition]
def statements : Steps Symbol .sealed := [.publish 0 (line .large),.publish 1 NaturalSignature.lineAt]

theorem natural : Decision M refer .standard [] .empty .sealed (refer 0) (line .large) (.family largeNat) := by
  rw [← proposed]
  exact .family proposal decisions

theorem add (F : Host) : Decision M refer .standard library theory .sealed
    (refer 1) NaturalSignature.lineAt (.constant addition) := by
  have offer : MixedDeclaration.Offer M library theory .sealed addition NaturalSignature.lineAt := by
    rw [NaturalSignature.lineAt,← PropextAdmission.publish_zero_eq_self (N := Symbol)
      (saying NaturalSignature.statement (UnseenValues.defined NaturalSignature.value))]
    exact .definition (NaturalSignature.request F) NaturalSignature.write_statement NaturalSignature.write_value
  exact .ordinary offer (by nofun) PublishedAddition.usual.absent PublishedAddition.usual.ordinary

theorem plan (F : Host) : Plan M refer .standard .sealed [] .empty statements events := by
  refine .publish natural (.publish ?_ .empty)
  have tail := add F
  rw [NaturalEquations.same_library] at tail
  exact tail

theorem ready : (publishing Symbol .sealed).Scoped [] statements := by
  refine ⟨⟨by decide +kernel,?_⟩,⟨by decide +kernel,?_⟩,trivial⟩
  · intro _ _; rfl
  · have good := NaturalSignature.ready .sealed
    rw [NaturalEquations.same_library] at good
    exact good

theorem both (F : Host) :
    Checks F .sealed [] statements ∧ Builds .standard (result .empty events) (collect .empty .empty events) := by
  obtain ⟨built,run⟩ := (plan F).run .empty ready
  exact ⟨run F,built⟩

end
end NaturalHistory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
