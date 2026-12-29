module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# What a selected synthesis establishes about its application spine

The selection stops at the last executable clause. A meaning
declaration is available to the soundness proof but cannot supply
an extra way of synthesizing a type.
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

namespace ApplicationAnswer

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open GuardedPremises (Query Facts)
open ParametricSource (objects)
open SuppliedJudgments
open ApplicationReading
open RelativeInduction (Witness)
open Files (Names Issued)
open Ordinary (From)

variable {B : Frame (objects logicText Empty)}
    {M : Places B.Names}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices B)}
    {A : Files.Closed B → Prop} (lines : DeclaresOnce M (recordedLines logic A))

abbrev Result (lines : DeclaresOnce M (recordedLines logic A)) :=
  HoldsInWorlds (B := movedFrame logic.withSplices B) (N := inNumbers) (X := noParameters)
    (M := M) (Widely (answering lines).wider belowMotives
      (MeaningApart (B := movedFrame logic.withSplices B) lines))

abbrev Seen (lines : DeclaresOnce M (recordedLines logic A)) :=
  Witness (B := movedFrame logic.withSplices B) inNumbers noParameters M (Result lines)

abbrev Question (B : Frame (objects logicText Empty)) :=
  Query TextJudgments (movedFrame logic.withSplices B)

abbrev Inside (lines : DeclaresOnce M (recordedLines logic A)) :=
  fun q : Query (JudgmentsWithProofs.table TextJudgments (nothing K)) (movedFrame logic.withSplices B) =>
    Result lines q ∧ Read (Seen lines) (codeSequent (A := movedFrame logic.withSplices B) noParameters M inNumbers q)

theorem closed {ps : List Nat} (inside : ∀ i ∈ ps, i < firstFact) :
    (pageOf (withRules text (part text.rules ps))).proving.Closed
      (movedFrame logic.withSplices B) (Inside lines) := by
  refine RelativeInduction.selected formers noParameters M (P := Read (Seen lines)) text_coded.1
    (fun i m => (inside i m).trans_le Files.firstFact_inside) text_coded.2
    (answering lines).closed (fun _ _ _ mem scope => assumed _ scope mem) ?_
  intro c mem
  obtain ⟨i,there,ok⟩ := List.mem_filterMap.mp mem
  apply ApplicationSteps.keeps
  exact List.mem_of_getElem? (i := i) (by rwa [List.getElem?_take_of_lt (inside i there)])

theorem other {q : Query (JudgmentsWithProofs.table TextJudgments (nothing K))
    (movedFrame logic.withSplices B)}
    (skip : watch (inNumbers.place q.conclusion.head.index) = false) (known : Result lines q) :
    Inside lines q := by
  refine ⟨known,fun _ => .other ?_⟩
  change (statedBy (codeJudgment (A := movedFrame logic.withSplices B) inNumbers noParameters M q.conclusion)).any watch = false
  rw [statedBy_code,Option.any_some]
  exact skip

theorem claim {Γ : List (Ty K Empty)}
    (hs : Facts (JudgmentsWithProofs.table TextJudgments (nothing K)) (movedFrame logic.withSplices B) Γ)
    (j : HypotheticalJudgments.JudgmentAt
      (SortInstantiation.arities (CollectionSplices.extend (.ofList text.constructors)) (claims K) Empty)
      (movedFrame logic.withSplices B) Γ) : Inside lines ⟨Γ,hs,plain (tested j)⟩ := by
  apply other
  · change watch (inNumbers.judgment (.inr j.head.index)) = false
    generalize j.head.index = test
    rcases test with (⟨_ | _⟩ | _ | _) <;> decide +kernel
  · obtain ⟨skip,large⟩ := Files.claims_apart j.head.index
    exact (answering lines).mem_of_everywhere skip
      (fun _ _ states => .inr (.inl (by rw [states]; exact large)))

theorem inspect {q : Question B} {ps : List Nat} (inside : ∀ i ∈ ps, i < firstFact)
    (ran : Selection.Runs text F ps (EqualityLaw ⊔ Told (Files.inputs A)) q) :
    Inside lines (allProved q) := by
  let k := withRules text (part text.rules ps)
  have answered : Answers k F (Files.inputs A) q := (FamilyFormation.executionWith_iff _ _ _ _ _).mp ran
  refine mem_of_answered (k := k) (closed lines inside) (claim lines) ?_ answered
  rintro _ _ @⟨goal,premise,Δ,δ,hs⟩ -
  rcases premise with ordinary | observed
  · obtain ⟨_,⟨i,line,rfl⟩,rfl⟩ := ordinary
    have same : plain (tests := nothing K) (moved δ (onKernel logic i)) =
        everywhere Δ (plain (onKernel logic i)) :=
      moved_closed δ (plain (tests := nothing K) (onKernel logic i))
    have issued : inNumbers.place (plain (tests := nothing K) (onKernel logic i)).head.index =
        issuedNumber := lines.issues _ ⟨i,line,rfl⟩
    refine cast (congrArg (fun j => Inside lines ⟨Δ,hs.map plain,j⟩) same.symm) ?_
    apply other
    · change watch (inNumbers.place (plain (tests := nothing K) (onKernel logic i)).head.index) = false
      rw [issued]; decide +kernel
    · exact (answering lines).line_mem ⟨i,line,rfl⟩ (hs.map plain)
  · have same : ∀ q : Question B, Report text q → Report k q := by
      intro q h
      cases h with | claim hs j => exact Report.claim (k := k) hs j
    cases same goal observed with
    | claim _ j => exact claim lines (hs.map plain) (moved δ j)


variable {Γ : List (Ty K Empty)}
    {hs : Facts (JudgmentsWithProofs.table TextJudgments (nothing K)) (movedFrame logic.withSplices B) Γ}

abbrev Permitted (M : Places B.Names) (A : Files.Closed B → Prop)
    (hs : Facts (JudgmentsWithProofs.table TextJudgments (nothing K)) (movedFrame logic.withSplices B) Γ) :=
  CodedDerivations.Given inNumbers noParameters M levelSemantics leanKinds
    ((logic.recorded text).DerivesBy (Lines (recordedLines logic A))) hs

abbrev here (lines : DeclaresOnce M (recordedLines logic A))
    (hs : Facts (JudgmentsWithProofs.table TextJudgments (nothing K)) (movedFrame logic.withSplices B) Γ)
    (t : Tree) :=
  Seen lines ⟨Γ.map (codeTy inNumbers.formers noParameters.number),
    hs.map (codeJudgment (A := movedFrame logic.withSplices B) inNumbers noParameters M),t⟩

theorem holds (ctx : Permitted M A hs) {t : Tree} (yes : here lines hs t) :
    MeaningApart lines ⟨Γ,.inl ⟨hs,ctx⟩⟩ t := by
  obtain ⟨⟨Δ,ys,a⟩,eq,valid⟩ := yes
  obtain ⟨sorts,facts,rfl⟩ := SequentCode.mk.inj eq
  obtain rfl := List.map_injective_iff.mpr (codeTy_injective inNumbers.formers noParameters) sorts
  obtain rfl := List.map_injective_iff.mpr
    (codeJudgment_injective inNumbers noParameters (A := movedFrame logic.withSplices B) M) facts
  exact OpenAnswers.local_meaning (answering lines) (q := ⟨Δ,ys,a⟩) ctx
    (fun h mem => .inr (.inr (Layers.holds_of_already (ctx.holds h mem)))) valid

end ApplicationAnswer
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
