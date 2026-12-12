module

public import Mettapedia.Machines.ProgramVisibility
public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaCallGrain
public import Mettapedia.Languages.MeTTa.ContextualTransform.AdaptiveStorePrograms
public import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics
public import Mettapedia.GSLT.Contracts.LiveTheoryProjections

/-!
# When a reached PeTTa occurrence observes the program

Dispatch, argument modes and clause selection are separate observations.
Changing when one is made does not change the lifetime of an already
selected clause list or of argument modes already read at application entry.
The evaluator and its resumption rule are shared with PeTTaWorldSemantics.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaProgramVisibility

open Mettapedia.Machines.ProgramVisibility (Grain Site)
open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Search Trace)
open PeTTaWorldSemantics (Expr Model eval invokeAtEntry ArgumentMode)

variable {World Name Value Edit Candidate : Type}

inductive ObservationKind where
  | dispatch | modes | clauses
  deriving DecidableEq

/-- An observation chooses a boundary independently of the others. -/
abbrev Policy := ObservationKind → Grain

/-- The live reading, the intended PeTTa semantics (P-DEF-4): every
observation is made where its occurrence is reached. -/
def live : Policy := fun _ => .read

/-- Staging at `grain` decides literal dispatch and argument modes at that
boundary. An occurrence decided as a call still selects clauses at
invocation. Explicit retranslation can give a different unit entry. Below read
grain, staging is fixing the decisions of a translation made at the boundary,
so a site whose translation makes the call entry's decisions has the call
staging (`PeTTaReadingTargets.staged_eq_of_same_decisions`). -/
def staged (grain : Grain) : Policy
  | .dispatch | .modes => grain
  | .clauses => .read

def withViews (model : Model World Name Value Edit Candidate)
    (policy : Policy) (saved : Site World) : Model World Name Value Edit Candidate :=
  { model with
    argumentModes := fun world name =>
      model.argumentModes ((policy .modes).sample { saved with reached := world }) name
    candidates := fun world name =>
      let site := { saved with reached := world }
      if (model.candidates ((policy .dispatch).sample site) name).isEmpty then []
      else model.candidates ((policy .clauses).sample site) name }

/-- Run the source using the chosen observations. Effects update the
current world, including while a search remains suspended. -/
def evaluate (model : Model World Name Value Edit Candidate)
    (policy : Policy) (saved : Site World) (body : Expr Name Value Edit) : Search World Value :=
  eval (withViews model policy saved) body

theorem withViews_live (model : Model World Name Value Edit Candidate) (saved : Site World) :
    withViews model live saved = model := by
  have candidates : (fun world name =>
      if (model.candidates world name).isEmpty then [] else model.candidates world name) =
      model.candidates := by
    funext world name
    cases model.candidates world name <;> rfl
  change { model with argumentModes := model.argumentModes, candidates := fun world name =>
    if (model.candidates world name).isEmpty then [] else model.candidates world name } = model
  rw [candidates]

theorem evaluate_live (model : Model World Name Value Edit Candidate) (saved : Site World)
    (body : Expr Name Value Edit) :
    evaluate model live saved body = eval model body := by
  rw [evaluate, withViews_live]

/-- Enter the listed boundaries in `entry` without executing the body yet. A
fresh scope, call or translated unit can be placed at different points in a
continuation. Reaching an occurrence is not a boundary that can be entered. A
called body, a lambda's body and `eval` enter a fresh translation at a call,
`[.unit, .call]`, in an implementation that translates or refreshes them there. -/
def enterBoundaries (boundaries : List Grain) (saved : Site World) (entry : World) :
    Site World where
  translated := if Grain.unit ∈ boundaries then entry else saved.translated
  scopeEntry := if Grain.scope ∈ boundaries then entry else saved.scopeEntry
  entered := if Grain.call ∈ boundaries then entry else saved.entered
  reached := saved.reached

/-- Entering otherwise inert boundaries, as for an immediately invoked
zero-argument wrapper with the same body and bindings. -/
def enter (model : Model World Name Value Edit Candidate)
    (policy : Policy) (saved : Site World) (boundaries : List Grain)
    (body : Expr Name Value Edit) : Search World Value :=
  fun world => evaluate model policy (enterBoundaries boundaries saved world) body world

/-- Erasing or adding only entry boundaries is transparent under the live
reading. Equality includes effects and resumption, even under a prefix. -/
theorem erase_boundary_live (model : Model World Name Value Edit Candidate)
    (saved : Site World) (boundaries : List Grain) (body : Expr Name Value Edit) :
    enter model live saved boundaries body = evaluate model live saved body := by
  funext world
  simp only [enter, evaluate_live]

/-- Once one clause has been selected, it can be unfolded with its actual
argument values and current world. The singleton condition concerns the
alternatives selected by invocation, after the argument computations. -/
theorem unfold_selected (model : Model World Name Value Edit Candidate)
    (policy : Policy) (saved : Site World) (head : Name) (arguments : List Value)
    {world : World} {candidate : Candidate}
    (selection : (withViews model policy saved).candidates world head = [candidate]) :
    invokeAtEntry (withViews model policy saved) head arguments world =
      model.runCandidate candidate arguments world := by
  rw [PeTTaWorldSemantics.invokeAtEntry_selected _ _ _ selection]
  exact PeTTaWorldSemantics.Trace.append_done _

/-- The altered world is passed to the body of each subsequent selected
candidate, while the identity and order of the remaining choices are fixed. -/
theorem entered_call_keeps_alternatives (model : Model World Name Value Edit Candidate)
    (policy : Policy) (saved : Site World) (head : Name) (arguments : List Value)
    {world : World} {first : Candidate} {rest : List Candidate}
    (selection : (withViews model policy saved).candidates world head = first :: rest) :
    invokeAtEntry (withViews model policy saved) head arguments world =
      (model.runCandidate first arguments world).append fun resumed =>
        ((Search.superpose rest).bind fun alternative => model.runCandidate alternative arguments) resumed :=
  PeTTaWorldSemantics.invokeAtEntry_selected _ _ _ selection

/-- Agreement on modes, callability and the selected ordered equations
implies equality of the evaluators, even when later effects change data. -/
theorem evaluate_eq_of_views (model : Model World Name Value Edit Candidate)
    (first second : Policy) (older newer : Site World)
    (modes : ∀ world name,
      (withViews model first older).argumentModes world name =
        (withViews model second newer).argumentModes world name)
    (selection : ∀ world name,
      (withViews model first older).candidates world name =
        (withViews model second newer).candidates world name)
    (body : Expr Name Value Edit) :
    evaluate model first older body = evaluate model second newer body := by
  have modeFunctions := funext fun world => funext (modes world)
  have selectedFunctions := funext fun world => funext (selection world)
  apply congrArg (fun evaluation => eval evaluation body)
  dsimp only [withViews] at modeFunctions selectedFunctions
  unfold withViews
  rw [modeFunctions, selectedFunctions]

/-- All policies agree when program observations are constant across the
available worlds. Edits to data and other effects need not be constant. -/
theorem evaluate_eq_of_constant_program (model : Model World Name Value Edit Candidate)
    (first second : Policy) (older newer : Site World)
    (modes : ∀ (before after : World) (name : Name),
      model.argumentModes before name = model.argumentModes after name)
    (clauses : ∀ (before after : World) (name : Name),
      model.candidates before name = model.candidates after name)
    (body : Expr Name Value Edit) :
    evaluate model first older body = evaluate model second newer body := by
  apply evaluate_eq_of_views model first second older newer _ _ body
  · intro world name
    exact modes _ _ name
  · intro world name
    simp only [withViews]
    rw [clauses ((first .dispatch).sample { older with reached := world })
      ((second .dispatch).sample { newer with reached := world }) name,
      clauses ((first .clauses).sample { older with reached := world })
        ((second .clauses).sample { newer with reached := world }) name]

/-- A unit refreshed by covered edits uses the same plan as a fresh read
at the next entry. The existing staged semantics supplies the invariant. -/
theorem refreshed_entry (store : World → Name → Value) (world : World)
    (edits : PeTTaCallGrain.Edits World Name) (covered : PeTTaCallGrain.Covered store world edits)
    (sources : List (Mettapedia.Machines.ReadOnlyQuery.Program Name Value Candidate))
    (execute : Candidate → Search World Value) :
    ∀ saved ∈ PeTTaCallGrain.refreshed store edits
        (sources.map (PeTTaWorldSemantics.DecisionStaging.capture (store world))),
      execute saved.plan (PeTTaCallGrain.finalWorld world edits) =
        PeTTaWorldSemantics.DecisionStaging.enterLive store saved.program execute
          (PeTTaCallGrain.finalWorld world edits) :=
  PeTTaCallGrain.every_call_is_live store world edits covered _
    (PeTTaCallGrain.loaded_store_current (store world) sources) execute

section EditFootprints

open Mettapedia.Machines
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)

/-- A covered edit outside every reached lookup's footprint leaves the
full observation trace invariant. A lookup that found no definition is
still a dependency; this uses the same footprint as translation refresh. -/
theorem run_eq_of_outside_edits {steps : Nat} {Key Fact Answer : Type}
    (history : VersionedValidation.History steps Key Fact) (footprint : Fin steps → Key → Bool)
    (covered : ∀ i, PeTTaStagedSemantics.Within
      (history i.castSucc) (history i.succ) (footprint i))
    (first second : Key → Grain)
    (program : ReadOnlyQuery.Program (ProgramVisibility.Request (Cut steps) Key) Fact Answer)
    (ordered : ∀ entry ∈ (ProgramVisibility.run history first program).reads,
      (first entry.1.2).sample entry.1.1 ≤ (second entry.1.2).sample entry.1.1)
    (outside : ∀ entry ∈ (ProgramVisibility.run history first program).reads, ∀ i : Fin steps,
      (first entry.1.2).sample entry.1.1 ≤ i.castSucc →
      i.succ ≤ (second entry.1.2).sample entry.1.1 → footprint i entry.1.2 = false) :
    ProgramVisibility.run history second program = ProgramVisibility.run history first program := by
  apply (ProgramVisibility.run_eq_iff history first second program).mpr
  intro entry member
  have same := VersionedValidation.eq_of_steps
    (f := fun time => history time entry.1.2) (ordered entry member)
      (fun i lo hi => (covered i entry.1.2 (outside entry member i lo hi)).symm)
  exact same.trans (ReadOnlyQuery.run_agrees _ _ entry member)

end EditFootprints

section Resolution

open Mettapedia.Machines
open Mettapedia.GSLT.Contracts.LiveTheoryProjections
open Mettapedia.GSLT.Contracts
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-- Replaying a named theory lookup must also validate the read that
discovered its ordered import path. Catalogue versions authorize later
reads of named declarations according to their own observation times. -/
theorem resolution_eq_of_revisions {steps : Nat} {Space : Type} [DecidableEq Space]
    (classify : Classifier String Atom) (worlds : Cut steps → LiveTheoryProjections.World Space Atom)
    (root : Space) (role : Role) (head : String)
    (sites : Nat → Port Space String → Site (Cut steps))
    (first second : Port Space String → Grain) :
    let history := fun time => read classify (worlds time)
    let query := ProgramVisibility.atSites sites 0 (resolve root role head)
    (∀ entry ∈ (ProgramVisibility.run history first query).reads,
      (first entry.1.2).sample entry.1.1 ≤ (second entry.1.2).sample entry.1.1) →
    (∀ entry ∈ (ProgramVisibility.run history first query).reads,
      revision classify worlds ((first entry.1.2).sample entry.1.1) (protects entry.1.2) =
        revision classify worlds ((second entry.1.2).sample entry.1.1) (protects entry.1.2)) →
    ProgramVisibility.run history second query = ProgramVisibility.run history first query := by
  dsimp only
  exact ProgramVisibility.run_eq_of_versions VersionedValidation.countingVersion_isVersioning

end Resolution

section Transform

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting (EquationStore)
open AdaptiveStorePrograms
open PeTTaStoreSelection (atomFrames)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (index)

/-- A program view is derived from the atoms published by the Transform
step. The same add, remove and query operations apply to definition and
type-assignment atoms. Collection preserves order and duplicate occurrences. -/
theorem program_view_after_transform {O : Type} [DecidableEq O] (label : O → Atom)
    (knowledge : EquationStore Atom) (consistent : atomFrames.Solvable (a := PUnit.unit) knowledge)
    (allocation : Allocation label) (state : State O) (command : Command) :
    index (decode label (target label knowledge consistent allocation state command).2) =
      index (source (decode label state) command).2 :=
  congrArg (fun result : Reply × List Atom => index result.2)
    (service_square label knowledge consistent allocation state command).symm

/-- The program view at the end of an adaptive edit sequence is the view
of the actual Transform run. Applying this to a prefix supplies its snapshot. -/
theorem program_view_after_transform_run {O Answer : Type} [DecidableEq O] (label : O → Atom)
    (knowledge : EquationStore Atom) (consistent : atomFrames.Solvable (a := PUnit.unit) knowledge)
    (allocation : Allocation label) (state : State O)
    (program : Mettapedia.Machines.ReadOnlyQuery.Program Command Reply Answer) :
    index ((realization label knowledge consistent allocation program state).last.2.map label) =
      index (Mettapedia.Machines.QueryState.run source program (decode label state)).state :=
  congrArg index (source_ends_at_realization label knowledge consistent allocation program state).symm

end Transform

#print axioms erase_boundary_live
#print axioms unfold_selected
#print axioms entered_call_keeps_alternatives
#print axioms evaluate_eq_of_constant_program
#print axioms refreshed_entry
#print axioms run_eq_of_outside_edits
#print axioms resolution_eq_of_revisions
#print axioms program_view_after_transform
#print axioms program_view_after_transform_run

end Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaProgramVisibility
