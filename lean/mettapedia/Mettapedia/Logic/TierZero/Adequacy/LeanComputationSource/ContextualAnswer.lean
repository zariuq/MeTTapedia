module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProgramSelection
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.OpenAnswers
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Agreement on open questions of the Lean logic

The answers are taken in the original context. Local hypotheses do
not become global declarations. A finite selection can use all of
the program's computational judgments, including side observations.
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

namespace ContextualAnswer

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (objects)
open Ordinary (From)
open Articles (Policy)
open Files (Names Issued)
open LogicSelection (positions included inside before)

variable {B : Frame (objects logicText Empty)}
    (M : Places B.Names) (F : GuardedPremises.Interpretation (movedFrame logic.withSplices B))
    {A : Files.Closed B → Prop} {q : Query Judged B}

/-- Answering a judgment where it stands, with the local context
in addition to the published library. -/
def Selected (A : Files.Closed B → Prop) (q : Query Judged B) : Prop :=
  ∃ ps, (∀ i ∈ ps, i < firstFact) ∧
    Selection.Runs text F ps (EqualityLaw ⊔ Told (Files.inputs A)) (kernelSequent logic q)

abbrev placed (q : Query Judged B) := allProved (kernelSequent logic q)

abbrev position (q : Query Judged B) := inNumbers.place (placed q).conclusion.head.index

abbrev GivenHere (A : Files.Closed B → Prop) (q : Query Judged B) :=
  CodedDerivations.Given inNumbers noParameters M levelSemantics leanKinds
    ((logic.recorded text).DerivesBy (Lines (recordedLines logic A))) (placed q).hypotheses

include M in
theorem run (proof : From A q) : Selected F A q := by
  obtain ⟨C⟩ := exists_interpretation B
  have ran := included.run (B₀ := B) noParameters M C F ((Ordinary.from_iff C _).mp proof)
  refine ⟨positions,before,Selection.extend (d := text) (places := positions) text_coded.1
    (fun _ x => x) inside (sup_le_sup le_rfl ?_) ran⟩
  intro ps goal h
  obtain ⟨it,δ,hs⟩ := h
  exact .use (Or.inl it) δ hs

theorem answered (ok : Selected F A q) : Answers text F (Files.inputs A) (kernelSequent logic q) := by
  obtain ⟨ps,inside,ran⟩ := ok
  exact Selection.with_reports (k := text) (given := Files.told A) (observations := Report text)
    (library := Files.told A) text_coded.1 (fun i m => (inside i m).trans_le Files.firstFact_inside)
    (fun _ h => h) (fun _ h => h) ran

set_option smartUnfolding false in
theorem derive (ordered : DeclaresOnce M (recordedLines logic A))
    (scope : GivenHere M A q) (object : position q < LogicRange.judgmentCount)
    (localGoal : aboutArticles (position q) = false)
    (ok : Selected F A q) : From A q := by
  obtain ⟨C⟩ := exists_interpretation B
  have rank := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp Files.logic_judgments _ (List.mem_range.mpr object))
  have noClaim : aboutClaims (position q) = false := by
    have cutoff : LogicRange.judgmentCount ≤ firstClaim := by decide +kernel
    exact Bool.eq_false_iff.mpr fun h => (Nat.not_le_of_lt (lt_of_lt_of_le object cutoff)) (Nat.ble_eq.mp h)
  refine (Ordinary.from_iff C _).mpr
    (OpenAnswers.derive (E := logic) (F := formers) (rules := text.rules) (answering ordered)
      (fun c => ?_) fits_logic (Files.wayBack Empty) Files.newToOpen C scope ?_ rank.1 ?_
      (answered F ok))
  · obtain ⟨other,large⟩ := Files.claims_apart c
    exact ⟨other,fun w t states => .inr (.inl (by rw [states]; exact large))⟩
  · intro j mem
    exact .inr (.inr (Layers.holds_of_already (scope.holds j mem)))
  · intro w holds
    have tag := statedBy_code inNumbers noParameters M (placed q).conclusion
    exact (Layers.holds_already tag (Nat.eq_of_beq_eq_true rank.2)).mp
      ((excepting_iff (T := Meaning ordered) tag noClaim w).mp
        ((excepting_iff (T := Excepting aboutClaims (Meaning ordered)) tag localGoal w).mp holds))

theorem iff_derived (ordered : DeclaresOnce M (recordedLines logic A))
    (scope : GivenHere M A q) (object : position q < LogicRange.judgmentCount)
    (localGoal : aboutArticles (position q) = false) :
    Selected F A q ↔ From A q :=
  ⟨derive M F ordered scope object localGoal,run M F⟩

end ContextualAnswer
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
