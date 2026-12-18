module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ExactIdentityElimination
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RequiredProperties

/-!
# Occurrences, order and revision on the retained record

Three Atlas obligations concern a definition's results as a collection: occurrences counted, unordered
results at the open top (a settled decision), and revisable worlds, where revision needs evidence
identity wherever overlap can occur.  This module tests them on the record of the twelve stated
obligations (`ExactIdentityElimination.RetainedJoint`), with the record's own objects: the world lists its
execution produces, each world carrying the choice path that reached it, and the declared producer view.

* **A qualified view determines the ordered answers** (`qualified_answers`).  Qualified observation, one
  of the twelve, requires the declared view to realize every permitted consumer, and the consumers of the
  declared protocol include the ordered list of answers.
* **Occurrences counted holds** for every qualified definition (`qualified_counts`), so on the retained
  record wherever qualified observation does (`retained_counts`): a repeated world is visible.
* **Unordered results at the open top fail** for every qualified definition, reading the open top at the
  declared producer view, as the obligation ledger does.  The view of `(choose a b)` differs from that of
  `(choose b a)` when the answers differ, although their answer bags agree (`qualified_choice_order`,
  `choice_bags_agree`), and no qualified view ignores order (`qualified_not_unordered`,
  `retained_not_unordered`).  The declared view must realize every permitted consumer, and one of them
  reads order; so, in this candidate, qualified observation as declared and the settled requirement are
  jointly unsatisfiable.  A bag view ignores order and counts occurrences, but is not qualified
  (`bagged_ignores_order`, `bagged_counts`, `bagged_not_qualified`).  Meeting both needs a protocol whose
  open-top view reads bags, with ordered answers as a separate observer.
* **Revision, on the world lists of actual runs.**
  - Append of independent occurrences merges exactly in `common`'s declared view (`append_exact`).
  - Union by choice path, the idempotent merge of two explorations of one computation
    (`union_idempotent`), does not: one run of `common` has two worlds with the same view and different
    paths (`markTwice_worlds`, `union_not_exact`).  A view that keeps the paths merges exactly
    (`union_exact_with_paths`).
  - Removal by path is not determined by the declared view either (`removal_not_exact`), and is with
    the paths (`removal_exact_with_paths`).
  - Union never retracts: the first exploration survives every union (`union_keeps`).

  So `common`'s declared view, the least that realizes its consumers
  (`ContextViews.readout_is_least`), supports revision of independent occurrences only; where
  explorations overlap, the view must keep the paths.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RetainedOccurrences

open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.GSLT.Core.ContextualLadder
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation SharedJudgmentFragment
open Mettapedia.GSLT.LanguageDef
open KernelAuthority SemanticEvidence
open ScopedComputation ScopedComputation.NativeExamples
open ExactIdentityElimination (RetainedJoint retainedStatedHolds)
open RequiredProperties (CountsOccurrences IgnoresOrder MergesExactly)

universe u v w w' uIndex uArtifact uEvidence

/-- A world of the producer scope: its choice path, answer, state bit and intents. -/
abbrev World := WorldResult Bool (Tower.Tm 2) ℕ

/-! ## What a qualified view must see -/

/-- The ordered answer consumer, after no operation. -/
def orderedAnswers (language : Assembly) : (language.observations .producer).Policy :=
  ⟨.producer, .nil, .answers .producer⟩

/-- **A qualified view determines the ordered answers.** -/
theorem qualified_answers {language : Assembly} (qualified : ContextualViewsQualified language)
    {first second : List World}
    (same : language.observe .producer first = language.observe .producer second) :
    first.map (·.answer) = second.map (·.answer) := by
  obtain ⟨realization⟩ := qualified.1 .producer
  have one := realization.agrees (orderedAnswers language) first
  have two := realization.agrees (orderedAnswers language) second
  rw [same] at one
  exact one.symm.trans two

/-- **Occurrences counted**: a qualified view sees a repeated world. -/
theorem qualified_counts {language : Assembly} (qualified : ContextualViewsQualified language) :
    CountsOccurrences (language.observe .producer) := by
  intro world same
  have lengths := congrArg List.length (qualified_answers qualified same)
  simp at lengths

/-- Two returns, chosen in a given order. -/
def chooseReturns (first second : Tower.Tm 2) : Code Tower.Head Operation 2 :=
  .choose (.returnValue first) (.returnValue second)

theorem chooseReturns_worlds (language : Assembly) (state : Bool) (branch : BranchTrace) :
    Code.worlds (language.execution 2).primitive ids (chooseReturns older newer) state branch =
      [⟨false :: branch, older, state, []⟩, ⟨true :: branch, newer, state, []⟩] :=
  rfl

/-- **Choice order is visible at the open top** of every qualified definition. -/
theorem qualified_choice_order {language : Assembly} (qualified : ContextualViewsQualified language)
    (state : Bool) (branch : BranchTrace) :
    language.observe .producer (Code.worlds (language.execution 2).primitive ids (chooseReturns older newer)
        state branch) ≠
      language.observe .producer (Code.worlds (language.execution 2).primitive ids (chooseReturns newer older)
        state branch) := by
  intro same
  have answers := qualified_answers qualified same
  simp [chooseReturns, Code.worlds, older, newer, subst, ids] at answers

/-- The two choice orders have the same bag of answers. -/
theorem choice_bags_agree (language : Assembly) (state : Bool) (branch : BranchTrace) :
    (((Code.worlds (language.execution 2).primitive ids (chooseReturns older newer) state branch).map
        (·.answer) : List _) : Multiset (Tower.Tm 2)) =
      (((Code.worlds (language.execution 2).primitive ids (chooseReturns newer older) state branch).map
        (·.answer) : List _) : Multiset (Tower.Tm 2)) :=
  Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ [])

/-- **No qualified view ignores order.** -/
theorem qualified_not_unordered {language : Assembly} (qualified : ContextualViewsQualified language) :
    ¬ IgnoresOrder (language.observe .producer) := by
  intro ignores
  let left : World := ⟨[false], older, false, []⟩
  let right : World := ⟨[true], newer, false, []⟩
  have answers := qualified_answers qualified (ignores [left, right] [right, left] (List.Perm.swap _ _ []))
  simp [left, right, older, newer] at answers

/-! ## On the retained record -/

section Retained

variable {C : Cwf.{u, v, w, w'}} {Index : Type uIndex} {targets : Index → AdmissionObject.{uArtifact}}

/-- **Occurrences counted on the retained record**, wherever qualified observation holds there. -/
theorem retained_counts (joint : RetainedJoint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets)
    (observed : retainedStatedHolds .qualifiedObservation joint) :
    CountsOccurrences (joint.1.observe .producer) :=
  qualified_counts observed

/-- **Unordered results fail on the retained record**, wherever qualified observation holds there. -/
theorem retained_not_unordered (joint : RetainedJoint.{u, v, w, w', uIndex, uArtifact, uEvidence} C targets)
    (observed : retainedStatedHolds .qualifiedObservation joint) :
    ¬ IgnoresOrder (joint.1.observe .producer) :=
  qualified_not_unordered observed

end Retained

/-- `common` qualifies its declared views, as one of its twelve obligations. -/
theorem common_views : ContextualViewsQualified common :=
  (SharedJudgmentFragment.common_qualified .contextualViews (by decide))

theorem common_counts : CountsOccurrences (common.observe .producer) := qualified_counts common_views

theorem common_not_unordered : ¬ IgnoresOrder (common.observe .producer) :=
  qualified_not_unordered common_views

/-! ## A bag view: unordered, counting, not qualified -/

/-- The entries a view keeps at each scope. -/
abbrev Entry : ContextViews.Scope → Type
  | .producer => Tower.Tm 2 × Bool
  | .resumed => Tower.Tm 2 × List ℕ

/-- `common` with its declared readouts taken as bags. -/
def bagged : Assembly :=
  { common with
    View := fun scope => Multiset (Entry scope)
    observe := fun
      | .producer, worlds => ((worlds.map fun world => (world.answer, world.state) : List _) : Multiset _)
      | .resumed, worlds => ((worlds.map fun entry => (entry.2.answer, ContextViews.newIntents entry) : List _) :
          Multiset _)
    compactResume := Multiset.map fun entry => (.pair entry.1 (.refl entry.1), [if entry.2 then 30 else 40]) }

theorem bagged_ignores_order : IgnoresOrder (bagged.observe .producer) := by
  intro first second perm
  change ((first.map fun world => (world.answer, world.state) : List _) : Multiset (Entry .producer)) =
    ((second.map fun world => (world.answer, world.state) : List _) : Multiset (Entry .producer))
  exact Multiset.coe_eq_coe.mpr (perm.map _)

theorem bagged_counts : CountsOccurrences (bagged.observe .producer) := by
  intro world same
  change (([world].map fun world => (world.answer, world.state) : List _) : Multiset (Entry .producer)) =
    (([world, world].map fun world => (world.answer, world.state) : List _) : Multiset (Entry .producer)) at same
  have cards := congrArg Multiset.card same
  simp at cards

/-- **The bag view is not qualified**: it cannot answer the ordered answer consumer. -/
theorem bagged_not_qualified : ¬ ContextualViewsQualified bagged :=
  fun qualified => qualified_not_unordered qualified bagged_ignores_order

/-! ## Revision: append, union by choice path, removal -/

/-- **Append of independent occurrences** merges exactly in `common`'s declared view. -/
theorem append_exact : MergesExactly (W := List World) (· ++ ·) (common.observe .producer) :=
  ⟨fun (first second : List (Tower.Tm 2 × Bool)) => first ++ second, fun _ _ => List.map_append ..⟩

/-- **Union by choice path**: the first exploration, then the worlds of the second whose path it lacks.
Paths identify worlds among explorations of one computation from one root; explorations from independent
roots would also need the root in the identifier. -/
def unionByPath (first second : List World) : List World :=
  first ++ second.filter fun world => !(first.map (·.branch)).contains world.branch

/-- Union by path is idempotent: importing the same exploration again adds nothing. -/
theorem union_idempotent (worlds : List World) : unionByPath worlds worlds = worlds := by
  unfold unionByPath
  rw [List.filter_eq_nil_iff.mpr, List.append_nil]
  intro world member
  simpa using List.mem_map_of_mem (f := (·.branch)) member

/-- **Union never retracts**: the first exploration survives every union. -/
theorem union_keeps (first second : List World) : first <+: unionByPath first second :=
  List.prefix_append _ _

/-- Marking the older variable true, by either of two choices. -/
def markTwice : Code Tower.Head Operation 2 := .choose (.call .markTrue older) (.call .markTrue older)

/-- One run of `common` reaches two worlds with the same answer, state and intents, by different paths. -/
theorem markTwice_worlds :
    Code.worlds (common.execution 2).primitive ids markTwice false [] =
      [⟨[false], older, true, [10]⟩, ⟨[true], older, true, [10]⟩] :=
  rfl

/-- **Union by path does not merge exactly in `common`'s declared view.** -/
theorem union_not_exact : ¬ MergesExactly unionByPath (common.observe .producer) := by
  rintro ⟨combine, exact⟩
  let left : World := ⟨[false], older, true, [10]⟩
  let right : World := ⟨[true], older, true, [10]⟩
  have sameView : common.observe .producer [left] = common.observe .producer [right] := rfl
  have merged := (exact [left] [left]).trans
    ((congrArg (combine (common.observe .producer [left])) sameView).trans (exact [left] [right]).symm)
  have lengths := congrArg List.length merged
  simp [unionByPath, left, right, common, ContextViews.readout] at lengths

/-- A view that keeps the choice paths. -/
def withPaths (worlds : List World) : List (BranchTrace × Tower.Tm 2 × Bool) :=
  worlds.map fun world => (world.branch, world.answer, world.state)

/-- **With the paths, union merges exactly.** -/
theorem union_exact_with_paths : MergesExactly unionByPath withPaths := by
  refine ⟨fun first second => first ++ second.filter fun entry => !(first.map (·.1)).contains entry.1,
    fun first second => ?_⟩
  simp only [unionByPath, withPaths, List.map_append, List.map_map, List.filter_map]
  rfl

/-- Removal of the world reached by one path. -/
def removePath (path : BranchTrace) (worlds : List World) : List World :=
  worlds.filter fun world => world.branch != path

/-- **Removal by path is not determined by `common`'s declared view.** -/
theorem removal_not_exact :
    ¬ ∃ act : common.View .producer → common.View .producer,
      ∀ worlds, common.observe .producer (removePath [false] worlds) = act (common.observe .producer worlds) := by
  rintro ⟨act, exact⟩
  let left : World := ⟨[false], older, true, [10]⟩
  let right : World := ⟨[true], older, true, [10]⟩
  have sameView : common.observe .producer [left] = common.observe .producer [right] := rfl
  have removed := (exact [left]).trans ((congrArg act sameView).trans (exact [right]).symm)
  have lengths := congrArg List.length removed
  simp [removePath, left, right, common, ContextViews.readout] at lengths

/-- **With the paths, removal is exact.** -/
theorem removal_exact_with_paths (path : BranchTrace) (worlds : List World) :
    withPaths (removePath path worlds) = (withPaths worlds).filter fun entry => entry.1 != path := by
  simp only [removePath, withPaths, List.filter_map]
  rfl

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RetainedOccurrences
