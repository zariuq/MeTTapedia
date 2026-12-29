module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexedDouble
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Publishing an indexed family that uses an earlier definition

The actual constructor conclusion is formed in the local context
of the type former and its field. The global occurrence of `Nat.add`
is recovered from the previous publication. Nothing from the new
group may be used to type the index except the temporary type former
and the variable bound by the constructor.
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

open Spec (Expr LocalDecl InductDecl InductiveType Features Env)
open Spec.Revision.Layout (Request)
open NaturalHistory (one carrier seed addition)
open NaturalMembers (typeOf)
open PublishedAddition (file resultOf)
open AppliedFamily (field appAt)
open OpenContributions (Extension)
open UnseenValues (const headSays sameHead defined)
open ConstructorLookup (first)
open Elimination (inside under)
open HeadLevels (spine)

open IndexedDouble (before source current indexType stage rawAdd argument row body proposal request)
open FormationSpine (enter)
open EquationPermission (large)
open UnseenValues (sameLevel)
open SelectedSpine (reuse)

namespace IndexedPublication

noncomputable section

abbrev D := From (Issued source)
abbrev formerContext := enter stage []
abbrev constructorContext := inside formerContext (under typeOf)

theorem closed : (pageOf logicText).Closed Base D := (pageOf logicText).derivesBy_closed

theorem transfer {Ω : List (Ty H Empty)} {facts : Facts Judged Base Ω}
    {j : J Base Ω} (source : From (Issued []) ⟨Ω,facts,j⟩) :
    D ⟨Ω,facts,j⟩ := reuse (small := []) (fun _ m => nomatch m) source

theorem nat : D ⟨[],[],convert typeOf typeOf seed⟩ :=
  ReadbackAgreement.at_words (IndexedDouble.old_nat.assemble (.start (fun _ => rfl))).1 rfl rfl rfl

theorem sum : D ⟨[],[],convert rawAdd rawAdd NaturalSignature.statement⟩ := by
  have present : ((1 : Symbol),NaturalSignature.lineAt) ∈ source := List.mem_cons_self
  obtain ⟨same,seen⟩ := HeadIntroductions.seen (Ω := []) (facts := []) present
  rw [DefinitionLink.empty] at seen
  exact HeadInstantiation.constant_step seen same

theorem shift {Ω : List (Ty H Empty)} {facts : Facts Judged Base (expr::Ω)}
    {hs : Facts Judged Base Ω} {a A : T Base Ω expr}
    (proof : D ⟨Ω,hs,convert a a A⟩)
    (keep : ∀ j ∈ FamilyFormation.below expr hs, j ∈ facts) :
    D ⟨expr::Ω,facts,convert (under a) (under a) (under A)⟩ :=
  Substitutive.more (MixedTransport.move source)
    (Substitutive.weaken (MixedTransport.move source) [expr] proof) (fun _ h => keep _ h)

theorem kind : FormationSpine.Ready (Issued source) stage [] oneLevel := by
  refine ⟨⟨(before 0).universeAt (.imax one (.succ one)),?_⟩,?_,trivial⟩
  · exact ReadbackAgreement.at_words
      (IndexedDouble.initial_kind.assemble (.start (fun _ => rfl))).1 rfl rfl rfl
  · exact (FieldFormation.introduces closed).bindIndex typeOf
      ((FieldFormation.introduces closed).sort (transfer NaturalPublication.one))

theorem doubled : D ⟨[expr,expr],constructorContext,convert argument argument (under (under typeOf))⟩ := by
  have addition : D ⟨[expr,expr],constructorContext,convert (under (under rawAdd))
      (under (under rawAdd)) (under (under NaturalSignature.statement))⟩ :=
    shift (shift (facts := formerContext) sum (by intro _ h; cases h))
      (fun _ h => List.mem_cons_of_mem _ h)
  have input : D ⟨[expr,expr],constructorContext,convert (.var .zero) (.var .zero) (under (under typeOf))⟩ :=
    LocalBinding.lookup List.mem_cons_self
  have partialApp : D ⟨[expr,expr],constructorContext,
      convert (appAt noSorts (under (under rawAdd)) (.var .zero))
        (appAt noSorts (under (under rawAdd)) (.var .zero))
        (field (under (under typeOf)) (under (under (under typeOf))))⟩ :=
    ApplicationJudgment.derive closed (b := field (under (under (under typeOf)))
      (under (under (under (under typeOf))))) addition input
  exact ApplicationJudgment.derive closed (b := under (under (under typeOf))) partialApp input

theorem fields :
    row.Checks (Issued source) formerContext oneLevel large := by
  refine ⟨by nofun,?_⟩
  intro tel mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨List.mem_cons_self,⟨oneLevel,?_,FieldLevels.introduces closed
    (.lower (transfer NaturalPublication.maximum))⟩,?_⟩
  · exact shift nat (by intro _ h; cases h)
  · have family : D ⟨[expr,expr],constructorContext,convert (.var (.succ .zero)) (.var (.succ .zero))
        (under (under indexType))⟩ :=
      LocalBinding.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ApplicationJudgment.derive closed (b := under (under (under seed))) family doubled

theorem formed : D ⟨[],[],BlockFormation.formed oneLevel large body⟩ := by
  have initial := fun j h => (InductiveFiles.levels Symbol 0 j h).1
  have visible := FormationSpine.visible stage (fun j h => (InductiveFiles.levels Symbol 0 j h).2)
  refine (FormationSpine.ordinary_iff (A := Issued source)
    (fun j h => (InductiveFiles.prior_lines j h).1) initial stage oneLevel large [row.row]).mpr
      ⟨kind,?_,transfer NaturalPublication.one⟩
  intro r m
  obtain rfl := List.mem_singleton.mp m
  exact (InductiveFiles.row_iff row _ visible _ _).mpr fields

theorem eliminates : D ⟨[],[],Elimination.ask oneLevel body large⟩ :=
  Elimination.introduces closed (.high false (transfer NaturalPublication.maximum))

theorem decisions : proposal.Decisions :=
  ⟨MixedAnswers.observe M IndexedDouble.source_ordered (fun _ h => h) formed,
    MixedAnswers.observe M IndexedDouble.source_ordered (fun _ h => h) eliminates⟩

abbrev issued := proposal.line
def statements : Steps Symbol .sealed := NaturalHistory.statements ++ [.publish 3 issued]
def events := NaturalHistory.events ++ [Event.family request]

theorem decision : Decision M NaturalHistory.refer .standard source current .sealed
    (NaturalHistory.refer 3) issued (.family request) :=
  .family proposal decisions

theorem plan (F : Host) :
    Plan M NaturalHistory.refer .standard .sealed [] .empty statements events := by
  refine (NaturalHistory.plan F).append ?_
  rw [IndexedDouble.existing,IndexedDouble.theory_at]
  exact .publish decision .empty

theorem available : (3 : Symbol) ∉ source.map Prod.fst := (List.nodup_cons.mp IndexedDouble.pending_ordered).1

theorem printed : issued = InductiveAdmission.declaration oneLevel large
    (DeclaredFeatures.simpleAt noSorts) body :=
  (PropextAdmission.publish_zero_eq_self (N := Symbol)
    (InductiveAdmission.declaration oneLevel large (DeclaredFeatures.simpleAt noSorts) body))

theorem named :
    (publishing Symbol .sealed).Over (source.map Prod.fst) (s := (publishing Symbol .sealed).entry) issued := by
  rw [printed]
  rw [IndexedDouble.source,file,DefinitionLink.add,NaturalEquations.same_library,NaturalSession.library]
  intro c unused
  fin_cases c <;> first | exact (unused (by decide +kernel)).elim | rfl

theorem ready : (publishing Symbol .sealed).Scoped [] statements := by
  refine (RelativeSelection.scope_append (old := [])).mpr ⟨NaturalHistory.ready,?_⟩
  rw [IndexedDouble.existing]
  exact ⟨⟨available,named⟩,trivial⟩

theorem both (F : Host) :
    Checks F .sealed [] statements ∧ Builds .standard (result .empty events) (collect .empty .empty events) := by
  obtain ⟨built,run⟩ := (plan F).run .empty ready
  exact ⟨run F,built⟩

theorem publication : PublicExtension.Consequences (proposal.page IndexedDouble.accepted.valid) 3 source :=
  proposal.publishes IndexedDouble.accepted.valid decisions available

end
end IndexedPublication
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
