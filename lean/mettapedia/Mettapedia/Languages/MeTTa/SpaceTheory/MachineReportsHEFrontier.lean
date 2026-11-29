import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReportsEnumerations
import Mettapedia.Languages.MeTTa.SpaceTheory.HENativeTransformExamples

/-!
# HE on the machine: the equation lookup has no finite enumeration

HE selects equations by a complete frontier (`Steps.EquationFrontierRel`). Each stored equation that
matches contributes its work under an alpha variant (`Steps.AlphaVariantRel`): **any** injective
renaming of the equation's variables whose images avoid the names visible to the query. The
relation is defined by that existential; no renaming is distinguished. So one lookup is related to
infinitely many frontiers, one for each fresh name, and HE's evaluation takes a step to each.

The machine answers a condition by a finite list. This module proves that no list answers HE's
lookup completely, and that the soundness half of the report holds for every sound list.

* `lookup_steps`: from the call of `a` at type `Atom`, in a space holding `(= a $x)`, HE's
  evaluation steps, for **every** string `fresh`, to the configuration holding the equation's work
  with `$x` renamed to `$fresh`; these configurations are pairwise distinct (`selected_injective`).
* `machine_misses_a_lookup`: for **every** enumeration, the machine's finitely many firings from the
  store holding the call miss one of these steps.
* `complete_unsatisfiable`: hence the completeness hypothesis of `he_machine_reports_iff` fails for
  every enumeration at this call: no enumeration makes that theorem unconditional.
* `merge_presentations`: a second unbounded choice in the same relation: the logical merge
  (`LogicalMergeRel`) relates one pair of binding records to infinitely many presentations, so fixing
  the fresh names alone would still leave the frontier unbounded once the query binds a variable.
* `no_frontier_function`, `no_merge_function`: neither relation is the graph of a list-valued
  function, so neither can be supplied as a function parameter with its defining property.
* `he_machine_reports_sound`: **what holds unconditionally**: with any sound enumeration, the
  machine running HE's rules reports only what HE's evaluation reports, at every demand.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.Enumerations.HEFrontier

open Mettapedia.GSLT
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted reports ofTerm)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions (Fires Sound CompleteAt)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (Bindings matcher semantics answers bagOf machineSystem
  exists_readsBag fires_of_theory_step)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Policy Result WorldEnvironment)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps
open Mettapedia.Languages.MeTTa.HE.Spec.Match.Merge (semanticLoopFree_empty AtomOccurs)
open Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation (LogicalMergeRel)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls (World environment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Machines (ReadsBag)
open RuleSyntax.ComputedConditions (Condition RuleWithCondition relationGraph)
open HENativeOnTransform (Presentation)
open HEFocused (Focus)
open EvaluationObservations (heView heEmit)

/-- Rows with unknowns. -/
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-- HE's binding records. -/
local notation "HEBindings" => Mettapedia.Languages.MeTTa.HE.Bindings

/-- The empty binding record. -/
local notation "noBindings" => Mettapedia.Languages.MeTTa.HE.Bindings.empty

/-! ## One lookup, a step for every fresh name -/

/-- The equation `(= a $x)`. -/
def equation : Atom := .expression [.symbol "=", .symbol "a", .var "x"]

/-- The world whose active space holds the equation. -/
def world : World := fun active => if active then [equation] else []

/-- The call of `a`, with no bindings. -/
def input : HEInvocationEntry.Input := ⟨[], [], .symbol "a", Frame.empty⟩

/-- The call of `a` at type `Atom`. -/
def request : HEInvocationEntry.Request := .invoke input (.typed Atom.atomType)

/-- The configuration that asks for the equations of `a`. -/
def asking : Focus Bool World := ⟨world, true, .work request.task, [], [], []⟩

/-- The equation's work, with `$x` renamed to `$fresh`. -/
def work (fresh : String) : EquationWork :=
  ⟨0, .symbol "a", .var "x", .symbol "a", .var fresh, noBindings⟩

/-- The configuration holding the equation's work under the fresh name. -/
def selected (fresh : String) : Focus Bool World :=
  ⟨world, true, .work (HEInvocationEntry.Request.task (.retained input (some Atom.atomType) [work fresh])),
    [], [], []⟩

theorem selected_injective : Function.Injective selected := by
  intro first second same
  have works : [work first] = [work second] := by
    simpa [selected, HEInvocationEntry.Request.task] using same
  simpa [work] using works

/-- No name is visible to the lookup: the query is a symbol, the protected type is `Atom`, and there
are no bindings. -/
theorem nothing_visible (name : String) :
    ¬ QueryVisibleName [Atom.atomType] (.symbol "a") noBindings name := by
  rintro (occurs | ⟨atom, inside, occurs⟩ | ⟨value, assigned⟩ | ⟨key, value, assigned, _⟩ |
    ⟨left, right, equal, _⟩)
  · cases occurs
  · rw [List.mem_singleton.mp inside] at occurs
    cases occurs
  · cases assigned
  · cases assigned
  · cases equal

/-- **Any fresh name is an alpha variant**: swapping `x` with `fresh` renames the equation within HE's
law. -/
theorem alpha (fresh : String) :
    AlphaVariantRel [Atom.atomType] (.symbol "a") noBindings (.symbol "a") (.var "x") (.symbol "a")
      (.var fresh) := by
  refine ⟨Equiv.swap "x" fresh, (Equiv.swap "x" fresh).injective, .symbol "a", ?_, ?_⟩
  · have renamed := AlphaRenameAtomRel.variable (rename := Equiv.swap "x" fresh) "x"
    rwa [Equiv.swap_apply_left] at renamed
  · intro name _
    exact nothing_visible _

theorem merge : LogicalMergeRel noBindings noBindings noBindings := by
  refine ⟨Mettapedia.Languages.MeTTa.HE.BindingSourceAgreement.refl _, fun name => .var name, ?_⟩
  simp [Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.TypeBindingSatisfied,
    Mettapedia.Languages.MeTTa.HE.Bindings.empty]

/-- **The complete frontier of the lookup, for every fresh name.** -/
theorem frontier (fresh : String) :
    EquationFrontierRel (environment.view world true) [Atom.atomType] (.symbol "a") noBindings
      [work fresh] := by
  apply EquationFrontierRel.completed (blocks := [[work fresh]])
  exact .cons (.hit 0 (.symbol "a") (.var "x") (.symbol "a") (.var fresh) noBindings noBindings
    (alpha fresh) (.symSym "a" semanticLoopFree_empty) merge) .nil

/-- **HE's evaluation takes a step to the work under every fresh name.** -/
theorem lookup_steps (fresh : String) :
    (HEControlOnTransform.source environment .unmarked).Step (HEFocused.restore asking)
      (HEFocused.restore (selected fresh)) := by
  apply HEControlOnTransform.source_of_focus environment .unmarked (HEControlOnTransform.all_covered _)
  apply (HEInvocationEntry.step_iff environment .unmarked request world true [] [] [] (selected fresh)).mpr
  refine ⟨.query [work fresh], world, _, _, ⟨rfl, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro expected _
    simp [IsErrorRel, input, Entry.Value.erase]
  · simp [NonGroundedCallRel, Minimal.HostCall, Minimal.embeddedInstruction, input, environment,
      Entry.Value.erase]
  · have erased : input.value.erase = .symbol "a" := by simp [input, Entry.Value.erase]
    have protects : (HEInvocationEntry.Mode.typed Atom.atomType).protect input.live = [Atom.atomType] := rfl
    rw [erased, protects]
    exact frontier fresh

/-! ## No finite enumeration answers the lookup -/

/-- The store holding the lookup. -/
def start : Store Expr :=
  single (HEControlOnTransform.encodeFocus HENativeTransformExamples.code
    (HEFocused.focus (HEFocused.restore asking)))

/-- **Every enumeration misses a lookup step**: the machine's firings from the store holding the
lookup are finitely many, while HE's steps reach a distinct configuration for every fresh name. -/
theorem machine_misses_a_lookup (list : Condition ℕ RTm → Bindings → List Expr) :
    ∃ fresh : String, ¬ ∃ s', Fires matcher (answers list) HEControlOnTransform.rules start s' ∧
      bagOf s' = {HEControlOnTransform.encodeFocus HENativeTransformExamples.code (selected fresh)} := by
  by_contra every
  have all : ∀ fresh : String, ∃ s', Fires matcher (answers list) HEControlOnTransform.rules start s' ∧
      bagOf s' = {HEControlOnTransform.encodeFocus HENativeTransformExamples.code (selected fresh)} :=
    fun fresh => by
      by_contra none
      exact every ⟨fresh, none⟩
  choose next fired bag using all
  have within : ∀ fresh, next fresh ∈ Enumerations.successors list HEControlOnTransform.rules start :=
    fun fresh => (Enumerations.fires_iff_mem_successors _ _ _ _).mp (fired fresh)
  have injective : Function.Injective next := by
    intro first second same
    have bags := (bag first).symm.trans ((congrArg bagOf same).trans (bag second))
    exact selected_injective
      (HEControlOnTransform.encodeFocus_injective _ (Multiset.singleton_inj.mp bags))
  exact (Set.infinite_range_of_injective injective).mono (by
    rintro _ ⟨fresh, rfl⟩
    exact within fresh) (List.finite_toSet _)

/-- **No enumeration is complete at the lookup**: the completeness hypothesis of
`he_machine_reports_iff` fails, for every enumeration, at the store holding the lookup, which every
run of the machine from it reaches. -/
theorem complete_unsatisfiable (list : Condition ℕ RTm → Bindings → List Expr) :
    ¬ ∀ s, Relation.ReflTransGen (Fires matcher (answers list) HEControlOnTransform.rules) start s →
      CompleteAt semantics (answers list)
        (relationGraph (HEControlOnTransform.operations HENativeTransformExamples.code environment .unmarked))
        HEControlOnTransform.rules s := by
  intro complete
  obtain ⟨fresh, missed⟩ := machine_misses_a_lookup list
  obtain ⟨first, reads⟩ := exists_readsBag start (single_wellFormed _).1
  have shown : HEControlOnTransform.Shows HENativeTransformExamples.code (HEFocused.restore asking) first := reads
  obtain ⟨final, stepped, shownAfter⟩ := HEControlOnTransform.realize_step (O := ℕ) environment .unmarked
    HENativeTransformExamples.code shown (lookup_steps fresh)
  obtain ⟨s', fired, readsAfter⟩ := fires_of_theory_step he_fragment (single_wellFormed _)
    (complete _ .refl) reads stepped
  refine missed ⟨s', fired, ?_⟩
  have same := readsBag_unique readsAfter shownAfter
  rwa [HEFocused.focus_restore] at same

/-! ## The merge is unbounded too -/

/-- The bindings `$x = $y`. -/
def aliased : HEBindings := ⟨[], [("x", "y")]⟩

/-- **The logical merge relates one pair of binding records to infinitely many presentations**: the
equality `$x = $y` merged with no bindings is presented by any positive number of copies of it. -/
theorem merge_presentations (copies : ℕ) :
    LogicalMergeRel aliased noBindings ⟨[], List.replicate (copies + 1) ("x", "y")⟩ := by
  refine ⟨⟨fun valuation => ?_, fun name => ?_⟩, fun _ => .symbol "a", ?_⟩
  · simp [Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.TypeBindingSatisfied, aliased,
      Mettapedia.Languages.MeTTa.HE.Bindings.empty, List.mem_replicate]
  · simp [Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.specBindingVars, aliased,
      Mettapedia.Languages.MeTTa.HE.Bindings.empty, List.flatMap_replicate, List.mem_replicate]
  · simp [Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.TypeBindingSatisfied,
      List.mem_replicate]

theorem presentations_distinct :
    Function.Injective fun copies : ℕ => (⟨[], List.replicate (copies + 1) ("x", "y")⟩ : HEBindings) := by
  intro first second same
  have lengths := congrArg (fun b : HEBindings => b.equalities.length) same
  simpa using lengths

/-! ## No list-valued function has the frontier or the merge as its graph -/

/-- **No function lists the frontiers**: a function that lists, for every space, protected atoms,
query and bindings, exactly the frontiers HE's relation relates them to does not exist. Such a
parameter would be an unsatisfiable hypothesis, not an input. -/
theorem no_frontier_function :
    ¬ ∃ frontiers : Mettapedia.Languages.MeTTa.HE.Space → List Atom → Atom → HEBindings → List (List EquationWork),
      ∀ space live query incoming works,
        works ∈ frontiers space live query incoming ↔ EquationFrontierRel space live query incoming works := by
  rintro ⟨frontiers, exact⟩
  have listed : ∀ fresh : String, [work fresh] ∈
      frontiers (environment.view world true) [Atom.atomType] (.symbol "a") noBindings :=
    fun fresh => (exact _ _ _ _ _).mpr (frontier fresh)
  have injective : Function.Injective fun fresh : String => [work fresh] := by
    intro first second same
    simpa [work] using same
  exact (Set.infinite_range_of_injective injective).mono (by
    rintro _ ⟨fresh, rfl⟩
    exact listed fresh) (List.finite_toSet _)

/-- **No function lists the merges**: a function that lists, for every two binding records, exactly
the presentations the logical merge relates them to does not exist. -/
theorem no_merge_function :
    ¬ ∃ merges : HEBindings → HEBindings → List HEBindings,
      ∀ left right output, output ∈ merges left right ↔ LogicalMergeRel left right output := by
  rintro ⟨merges, exact⟩
  exact (Set.infinite_range_of_injective presentations_distinct).mono (by
    rintro _ ⟨copies, rfl⟩
    exact (exact _ _ _).mpr (merge_presentations copies)) (List.finite_toSet (merges aliased noBindings))

/-! ## What holds unconditionally: soundness -/

variable {Context World : Type}

/-- **With any sound enumeration, the machine running HE's rules reports only what HE's evaluation
reports**, at every demand, from the store holding a configuration's encoding. -/
theorem he_machine_reports_sound (env : WorldEnvironment Context World) (policy : Policy)
    (code : Presentation Context World) (list : Condition ℕ RTm → Bindings → List Expr)
    (sound : Sound semantics (answers list) (relationGraph (HEControlOnTransform.operations code env policy)))
    (source : WorldConfiguration Context World) (demand : Demand)
    (answer : Contracts.OccurrenceObservers.Result Result demand)
    (onMachine : reports (readCompleted (sys := machineSystem list HEControlOnTransform.rules)
      (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit
      (single (HEControlOnTransform.encodeFocus code (HEFocused.focus source)))) demand answer) :
    reports (completed (sys := HEControlOnTransform.source env policy) heView (·.finished = true) heEmit source)
      demand answer := by
  let e := HEControlOnTransform.encodeFocus code (HEFocused.focus source)
  obtain ⟨start, reads⟩ := exists_readsBag (single e) (single_wellFormed e).1
  have shown : HEControlOnTransform.Shows code source start := reads
  refine (EvaluationObservations.he_reports_iff (O := ℕ) env policy code shown demand answer).mpr ?_
  refine Enumerations.reports_of_machine he_fragment sound (single_wellFormed e) reads
    (ofTerm (HEControlOnTransform.Shows code) heView) (ofTerm (heStoreShows code) heView) ?_
    (·.finished = true) heEmit demand answer onMachine
  intro st s x readsHere
  constructor
  · rintro ⟨c, shownC, rfl⟩
    exact ⟨c, readsBag_unique readsHere shownC, rfl⟩
  · rintro ⟨c, storedC, rfl⟩
    refine ⟨c, ?_, rfl⟩
    change ReadsBag st {_}
    rw [← storedC]
    exact readsHere

end Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.Enumerations.HEFrontier
