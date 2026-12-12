module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldReportRenaming
import all Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldReportRenaming
public import Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls
import all Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls
import all Init.Data.Repr
import all Init.Data.ByteArray.Basic
import all Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming
import all Mettapedia.Languages.MeTTa.ContextualTransform.HEArgumentContexts
import all Mettapedia.Languages.MeTTa.ContextualTransform.HEReturnAndSpaces
import all Mettapedia.Languages.MeTTa.HE.CollectionStdlibSource
import all Mettapedia.Languages.MeTTa.HE.ContextualUnificationFrame
import all Mettapedia.Languages.MeTTa.HE.DeliveredArgumentPackets
import all Mettapedia.Languages.MeTTa.HE.EquationFrontierExtension
import all Mettapedia.Languages.MeTTa.HE.RecursiveExecution
import all Mettapedia.Languages.MeTTa.HE.WorldObservations
import all Mettapedia.GSLT.Contracts.OccurrenceExecution
import all Mettapedia.OSLF.Framework.GSLTTypeSynthesis
import all Mettapedia.Languages.MeTTa.ContextualTransform.HEStatefulContexts
import all Mettapedia.Languages.MeTTa.HE.ArgumentSelectionRenaming
import all Mettapedia.Languages.MeTTa.HE.ModuleSpace
import all Mettapedia.Languages.MeTTa.HE.RecursiveCorrectness
import all Mettapedia.Languages.MeTTa.HE.RecursiveMachine
import all Mettapedia.Languages.MeTTa.HE.Spec.Eval
import all Mettapedia.Languages.MeTTa.HE.Spec.Match.Completeness
import all Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance
import all Mettapedia.Languages.MeTTa.HE.WorldNativeRenaming
import all Mettapedia.GSLT.Contracts.OccurrenceObservers
import all Mettapedia.GSLT.Core.GSLT
import all Mettapedia.GSLT.Core.OperationalPathFibration
import all Mettapedia.GSLT.Distinction.SpanTransport
import all Mettapedia.OSLF.Framework.DerivedModalities
import all Mettapedia.OSLF.Framework.RewriteSystem
import all Mettapedia.OSLF.Syntax.ObservationClosure
/-!
# A named HE world with equivariant effects and saved frames

The existing ordered named-store operations act on atoms, and the existing append-only snapshot
service stores whole frames. A new name convention changes both, but not a context label or a
snapshot index. The diagnostic renderer here is explicitly name-insensitive; the standard
spelling-sensitive renderer is a negative control.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming.Examples

open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed
  (Frame Result WorldEnvironment WorldServices SnapshotServices Policy kindArgumentService kind_selection_transport rawLookup)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement (renameTypeVars)
open Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation (renameTypeVars_perm_injective)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual (WorldStepWith WorldLocalStepWith)
open EvaluationObservations (heView heEmit)
open Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls (execute)

abbrev Base := Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.World
abbrev World := Base × List Frame

def renameBase (p : Equiv.Perm String) : Equiv.Perm Base where
  toFun world label := (world label).map (renameTypeVars p)
  invFun world label := (world label).map (renameTypeVars p.symm)
  left_inv world := by funext label; simp [List.map_map, Function.comp_def]
  right_inv world := by funext label; simp [List.map_map, Function.comp_def]

def renameFrames (p : Equiv.Perm String) : Equiv.Perm (List Frame) where
  toFun := List.map (Frame.rename p)
  invFun := List.map (Frame.rename p.symm)
  left_inv saved := by simp [List.map_map, Function.comp_def]
  right_inv saved := by simp [List.map_map, Function.comp_def]

def renameWorld (p : Equiv.Perm String) : Equiv.Perm World := Equiv.prodCongr (renameBase p) (renameFrames p)

@[simp] theorem renameBase_apply (p : Equiv.Perm String) (world : Base) (label : Bool) :
    renameBase p world label = (world label).map (renameTypeVars p) := rfl

@[simp] theorem renameWorld_base (p : Equiv.Perm String) (world : World) :
    (renameWorld p world).1 = renameBase p world.1 := rfl

@[simp] theorem renameWorld_saved (p : Equiv.Perm String) (world : World) :
    (renameWorld p world).2 = world.2.map (Frame.rename p) := rfl

@[simp] theorem renameWorld_mk (p : Equiv.Perm String) (world : Base) (saved : List Frame) :
    renameWorld p (world, saved) = (renameBase p world, saved.map (Frame.rename p)) := rfl

@[simp] theorem renameWorld_symm (p : Equiv.Perm String) : (renameWorld p).symm = renameWorld p.symm := by
  apply Equiv.ext
  intro world
  rfl

private theorem mapUpdate (p : Equiv.Perm String) (world : Base) (label : Bool) (rows : List Atom) :
    renameBase p (Function.update world label rows) =
      Function.update (renameBase p world) label (rows.map (renameTypeVars p)) := by
  funext atLabel
  by_cases here : atLabel = label
  · subst atLabel; simp
  · simp [Function.update_of_ne here]

private theorem symbolGuard (p : Equiv.Perm String) (value : Atom) (tag : String) :
    renameTypeVars p value = .symbol tag ↔ value = .symbol tag := by
  simpa only [Renaming.atom_symbol] using (renameTypeVars_perm_injective p).eq_iff (a := value) (b := .symbol tag)

private theorem membershipGuard (p : Equiv.Perm String) (atom : Atom) (values : List Atom) :
    renameTypeVars p atom ∈ values.map (renameTypeVars p) ↔ atom ∈ values := by
  constructor
  · intro found
    obtain ⟨value, stored, equal⟩ := List.mem_map.mp found
    exact renameTypeVars_perm_injective p equal ▸ stored
  · exact List.mem_map_of_mem

theorem model_primitive_renames (p : Equiv.Perm String) (label : Bool) (world : Base) (command argument : Atom) :
    execute label (renameBase p world) (renameTypeVars p command) (renameTypeVars p argument) =
      ((execute label world command argument).1.map (renameTypeVars p), renameBase p (execute label world command argument).2) := by
  simp only [execute, symbolGuard, renameBase_apply, membershipGuard]
  split_ifs <;> simp [mapUpdate, List.map_append, List.map_erase (renameTypeVars_perm_injective p),
    Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.failure]

/-- This port is genuinely list-valued, including a successful zero-answer edit. The same snapshots
survive native edits; none are replaced by the old store. -/
def fetch (label : Bool) (world : World) (name operation data : Atom) (frame : Frame) : List (List Result × World) :=
  if name = .symbol "model-store" then
    let next := execute label world.1 operation data
    [(next.1.map (fun value => (Entry.Value.ofAtom value, frame)), (next.2, world.2))]
  else []

theorem fetch_renames (p : Equiv.Perm String) (label : Bool) (world : World) (name op data : Atom) (frame : Frame) :
    fetch label (renameWorld p world) (renameTypeVars p name) (renameTypeVars p op) (renameTypeVars p data) (frame.rename p) =
      (fetch label world name op data frame).map fun (rows, after) => (rows.map (Result.rename p), renameWorld p after) := by
  simp only [fetch, symbolGuard, renameWorld_base, renameWorld_saved, model_primitive_renames]
  split_ifs <;> simp [Result.rename, Entry.Value.rename_ofAtom, List.map_map, Function.comp_def]

def snapshots : SnapshotServices Bool World := SnapshotServices.appendModel Bool Base

theorem appendModel_transport (p : Equiv.Perm String) :
    SnapshotTransport p (renameWorld p) snapshots snapshots where
  capture := by
    intro label before frame payload after captured
    obtain ⟨rfl, rfl⟩ := captured
    simp [snapshots, SnapshotServices.appendModel]
  restore := by
    intro label world payload frame restored
    obtain ⟨index, rfl, present⟩ := restored
    refine ⟨index, rfl, ?_⟩
    simp only [renameWorld_saved, List.getElem?_map, present, Option.map_some]

def structuralDiagnostic : GroundedDispatch where
  executable _ := False
  outcome _ _ _ := False
  unifyBadArityMessage _ := "wrong arity"

def environment : WorldEnvironment Bool World where
  view world label := ⟨world.1 label⟩
  services := {
    contextPayload := Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.services.contextPayload
    nativeCall := fun scope world name op data frame rows after => (rows, after) ∈ fetch scope world name op data frame
    snapshots := some snapshots }
  dispatch := structuralDiagnostic
  lookup := rawLookup
  arguments := kindArgumentService

theorem ports (p : Equiv.Perm String) : Ports p (renameWorld p) environment environment where
  view := by intro world label; rfl
  contextPayload := rfl
  dispatch := rfl
  lookup := (Completed.renameCastLookup_rawLookup p).symm
  selections := kind_selection_transport p
  native := by
    intro label world name op data frame rows after allowed
    change (rows, after) ∈ fetch label world name op data frame at allowed
    change _ ∈ fetch label (renameWorld p world) (renameTypeVars p name) (renameTypeVars p op)
      (renameTypeVars p data) (frame.rename p)
    rw [fetch_renames]
    exact List.mem_map_of_mem allowed
  grounded := by intro label world live scope frame value outcome after allowed; exact allowed.elim
  snapshots := by
    intro service present
    have same : snapshots = service := Option.some.inj present
    cases same
    exact ⟨_, rfl, appendModel_transport p⟩

theorem model_completed (p : Equiv.Perm String) (policy : Policy) (start : WorldConfiguration Bool World)
    (trace : Mettapedia.GSLT.Contracts.OccurrenceObservers.Trace Result) :
    completed (sys := sourceTheory environment policy) heView (·.finished = true) heEmit start trace ↔
    completed (sys := sourceTheory environment policy) heView (·.finished = true) heEmit
      (configuration p (renameWorld p) start) (renameTrace p trace) := by
  apply completed_iff p (renameWorld p) (ports p) _ policy
  rw [renameWorld_symm]
  exact ports p.symm

def exchange : Equiv.Perm String := Equiv.swap "u" "v"

def repeatedWorld : World := (fun active => if active then [.var "u", .var "u"] else [], [Frame.empty])
def row (name : String) : Result := (Entry.Value.ofAtom (.var name), Frame.empty)

def entered : WorldConfiguration Bool World := ⟨repeatedWorld, true,
  .work (.minimal [] [] none (.expression .active [.symbol "call-native", .symbol "model-store",
    .symbol "read", .symbol "ignored"]) Frame.empty), [], []⟩

theorem native_two_publications :
    completed (sys := sourceTheory environment .unmarked) heView (·.finished = true) heEmit
      entered [[], [row "u"], [row "u"]] := by
  let read : WorldConfiguration Bool World := ⟨repeatedWorld, true, .returning [row "u", row "u"], [], []⟩
  let once : WorldConfiguration Bool World := ⟨repeatedWorld, true, .returning [row "u"], [], [row "u"]⟩
  let twice : WorldConfiguration Bool World := ⟨repeatedWorld, true, .returning [], [], [row "u", row "u"]⟩
  let system := sourceTheory environment .unmarked
  have native : system.Step entered read := .internal
    (.native (by simp [environment, fetch, repeatedWorld, execute, row, Entry.Value.erase]))
  have first : system.Step read once := .publish
  have second : system.Step once twice := .publish
  exact ⟨twice, .cons ⟨native⟩ (.cons ⟨first⟩ (.cons ⟨second⟩ (.refl twice))), rfl, rfl⟩

theorem renamed_native_keeps_sharing :
    completed (sys := sourceTheory environment .unmarked) heView (·.finished = true) heEmit
      (configuration exchange (renameWorld exchange) entered) [[], [row "v"], [row "v"]] := by
  have transported := (model_completed exchange .unmarked entered _).mp native_two_publications
  simpa [renameTrace, row, Result.rename, Entry.Value.rename_ofAtom, exchange] using transported

/-- In contrast, the renderer that prints a variable's spelling does not satisfy the unchanged
dispatch premise. Satisfying the native and snapshot premises alone does not erase this fact. -/
theorem spelling_renderer_is_not_fixed :
    let actual := Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.environment.dispatch
    actual ≠ Renaming.dispatch exchange actual := by
  dsimp only
  intro same
  let call := Atom.expression [.symbol "unify", .var "u", .symbol "yes", .symbol "no"]
  have equal := congrArg (fun dispatcher : GroundedDispatch => dispatcher.unifyBadArityMessage call) same
  have swapped : renameTypeVars exchange.symm call =
      .expression [.symbol "unify", .var "v", .symbol "yes", .symbol "no"] := by
    simp [call, exchange]
  have different : Mettapedia.Languages.MeTTa.HE.unifyBadArityMessage call ≠
      Mettapedia.Languages.MeTTa.HE.unifyBadArityMessage (renameTypeVars exchange.symm call) := by
    rw [swapped]
    decide +kernel
  exact different equal

end Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming.Examples
