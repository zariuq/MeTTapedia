module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeCorrespondence
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeControls
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypeQueryArity

/-! Ordered source controls: an actual solver witness, a private probe,
and productive answers before a certified nonexhausted tail. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeSourceControls

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes.OrderedSearch (Plan Searches Word)
open IntrinsicTypeFacts (signature TypeTerm named undefinedType)
open IndependentTypeOutput (row)
open MainlineRecursiveTypeQuery (Frame Issue run)
open MainlineRecursiveTypeSource (Goal Outcome Derives EquationReply post source_word_unique source_iff_execution)
open MainlineOpenTypeGuard (Annotation)
open MainlineRecursiveTypeControls (number tag seven nine pick x out declarations)

def request := row [named "g", pick x, nine]
def entrance := Frame.start [] request out
def orderedWord : Outcome := Word.read (run 1024 declarations 12 entrance request out)

theorem source_preserves_the_function_then_annotation_order :
    Derives 1024 12 declarations entrance request out orderedWord ∧
      orderedWord.frames.map (fun answer => (answer.read x, answer.read out)) = [(seven, number), (seven, named "Bonus")] ∧
      orderedWord.stop = none := by
  refine ⟨(source_iff_execution _ _ _ _ _ _ _).mpr rfl, ?_⟩
  cbv

theorem reversing_the_offers_does_not_give_a_source_derivation (reversed : Outcome)
    (backward : reversed.frames.map (fun answer => (answer.read x, answer.read out)) =
      [(seven, named "Bonus"), (seven, number)]) : ¬ Derives 1024 12 declarations entrance request out reversed := by
  intro alternative
  obtain ⟨exactWord, visible, _⟩ := source_preserves_the_function_then_annotation_order
  have same := source_word_unique exactWord alternative
  rw [← same, visible] at backward
  have different : ([(seven, number), (seven, named "Bonus")] : List (TypeTerm × TypeTerm)) ≠
      [(seven, named "Bonus"), (seven, number)] := by decide +kernel
  exact different backward

def freeScheme : List Annotation := [⟨0, named "openarrow", .var 0⟩]
def openRequest := row [named "openarrow", seven]
def openEntry := Frame.start [] openRequest tag
def openWord : Outcome := Word.read (run 256 freeScheme 4 openEntry openRequest tag)

theorem a_free_arrow_publishes_before_the_unbounded_tail :
    Derives 256 4 freeScheme openEntry openRequest tag openWord ∧
      openWord.frames.map (·.read tag) = [tag] ∧ openWord.stop = some (.openArrowSpine 0) := by
  refine ⟨(source_iff_execution _ _ _ _ _ _ _).mpr rfl, ?_⟩
  cbv

theorem the_free_arrow_prefix_does_not_prove_exhaustion (word : Outcome)
    (completed : word.stop = none) : ¬ Derives 256 4 freeScheme openEntry openRequest tag word := by
  intro claimed
  obtain ⟨actual, _, stops⟩ := a_free_arrow_publishes_before_the_unbounded_tail
  have same := source_word_unique actual claimed
  rw [← same, stops] at completed
  cases completed

def caller : Frame := Frame.start [] x tag
def pending : Issue := .depthLimit x tag
def trial : Goal := Plan.choice (post caller [(x, tag)]) (.stopped pending)

/-- This is a source derivation from the atomic proof and search rules
alone. The committed witness is deliberately not a published frame. -/
theorem privately_testing_a_refinement_keeps_the_entering_frame :
    Searches (EquationReply 128) (Plan.probe trial (.offer caller) .failure) ⟨[caller], none⟩ := by
  let refined : Subst signature := Subst.comp (Subst.id signature) (Subst.single 0 tag)
  have solved : unifyTotal (caller.equations ++ [(x, tag)]) = some refined := by
    rw [← unifyTotalStructural_eq_unifyTotal (σ := signature)]
    rfl
  exact .inspect (.choiceNext (.atom (.finite solved)) (.stopped pending)) (.offer caller)

theorem a_stopped_probe_does_not_prove_absence :
    Searches (EquationReply 128) (Plan.probe (.stopped pending) .failure (.offer caller)) ⟨[], some pending⟩ :=
  .inspect (.stopped pending) (.stopped pending)

theorem the_declared_skip_policy_has_a_real_operand_derivation :
    MainlineRecursiveTypeQuery.CheckedOperands [seven, nine] [undefinedType, named "_"] [(nine, named "_")] := by
  apply MainlineRecursiveTypeQuery.CheckedOperands.skipLiteralDomain
  apply MainlineRecursiveTypeQuery.CheckedOperands.visit (by decide +kernel)
  exact .nil

def sharedRange : List Annotation := [⟨0, named "idty", MainlineRecursiveTypeControls.arrow [x] x⟩]
def rangeRequest := row [named "idty", seven]
def rangeEntry := Frame.start [] rangeRequest undefinedType
def rangeWord : Outcome := Word.read (run 128 sharedRange 5 rangeEntry rangeRequest undefinedType)

theorem binding_the_range_to_undefined_does_not_skip_a_former_variable_domain :
    Derives 128 5 sharedRange rangeEntry rangeRequest undefinedType rangeWord ∧
      rangeWord.frames = [] ∧ rangeWord.stop = none ∧
      MainlineRecursiveTypeControls.values sharedRange rangeRequest out = [number] := by
  refine ⟨(source_iff_execution _ _ _ _ _ _ _).mpr rfl, ?_⟩
  cbv

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeSourceControls
