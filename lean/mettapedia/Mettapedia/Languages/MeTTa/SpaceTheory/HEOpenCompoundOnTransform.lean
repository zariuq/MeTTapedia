module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullOpenCompoundControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERecursivePullControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEMachine

@[expose] public section

/-!
# An open compound cast on Transform

The reached cast reads the local and imported annotations. It consumes the
proved rejection of the first occurrence and publishes the original
symbol with the frame of the first compatible occurrence.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEOpenCompoundOnTransform

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open HEPullOpenCompoundControls (limits snapshot repeated bad good assigned winningFrame
  winning_frame_exact reached_nonlinear_comparisons)
open HEPullStructuralComparison (Limits)
open HEImportedPullControls (b x source thread)
open HEImportedSymbolTypes (Key Value)
open TypeReadSupply (Supply)
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels)
open Mettapedia.Machines.ProgressObservation (observePath)

def view := snapshot true true
def value : Entry.Value := .symbol "x"
def site : CastSite := ⟨[], ["t"], value, repeated, Frame.empty⟩

def reads (budget : Limits) :
    HEPullWorld.Reads Unit Supply HEImportedPullApplicability.Cursor (List Frame) Key Value :=
  { HERecursivePullControls.reads with
    store := fun _ _ => view.read
    ports := fun p call => HEImportedPullApplicability.ports source call
      (HEPullStructuralComparison.comparison budget p)
    castPorts := fun p cast => HEPullCastChecked.ports source p cast.typeScope (some budget)
    cast_license := fun _ _ p cast =>
      HEPullCastChecked.licensed source p cast.typeScope _ cast.caller cast.expected (some budget)
    preserves_store := fun _ _ _ => rfl }

def environment : WorldEnvironment Unit Supply :=
  { HERecursivePullControls.environment with
    view := fun _ _ =>
      Space.ofList (view.visible.node.main.atoms ++ (view.visible.source 7).atoms) }

def initial : WorldConfiguration Unit Supply :=
  ⟨thread, (), .work (.atom site.live site.scope value site.expected site.caller), [], []⟩

abbrev Cursor := HEImportedPullApplicability.Cursor

def cursorOf : HEPullApplicability.Pull HEOrderedApplicability.Inferred Cursor → Cursor
  | .item _ cursor => cursor
  | _ => .family []

/-- The type reads do not depend on the comparison budget. Keep their reached
states separate so the symbolic comparison proofs do not evaluate the solver. -/
def opened : Option Cursor × Supply :=
  (run view.read (((reads limits).castPorts .ready site).beginTypes thread site.caller x site.expected)).answer

def localType : HEPullApplicability.Pull HEOrderedApplicability.Inferred Cursor × Supply :=
  (run view.read (((reads limits).castPorts .ready site).pullType opened.2
    (opened.1.getD (.family [])))).answer

def importedType : HEPullApplicability.Pull HEOrderedApplicability.Inferred Cursor × Supply :=
  (run view.read (((reads limits).castPorts .ready site).pullType localType.2 (cursorOf localType.1))).answer

private theorem opens_actual_annotations :
    opened.1 = some (opened.1.getD (.family [])) := by cbv

private theorem local_occurrence : localType.1 = .item (.type bad) (cursorOf localType.1) := by cbv

private theorem imported_occurrence : importedType.1 = .item (.type good) (cursorOf importedType.1) := by cbv

theorem reached_cast_selection (budget : Limits)
    (rejected : HEPullStructuralComparison.family budget .ready Frame.empty repeated bad = some [])
    (accepted : HEPullStructuralComparison.family budget .ready Frame.empty repeated good = some [winningFrame]) :
    HEPullCast.Selection view.read ((reads budget).castPorts .ready site) site.caller x site.expected thread
      (.selected (.matched good winningFrame [])) importedType.2 := by
  apply HEPullCast.CastTrace.selection
  refine ⟨opened.1.getD (.family []), opened.2, ?_, ?_⟩
  · change opened = (some (opened.1.getD (.family [])), opened.2)
    exact Prod.ext opens_actual_annotations rfl
  · refine HEPullCast.Walk.rejects (actual := bad) (reached := localType.2)
      (decision := .selected (.matched good winningFrame []))
      (later := cursorOf localType.1) (compared := localType.2) ?_ ?_ ?_
    · change localType = (.item (.type bad) (cursorOf localType.1), localType.2)
      exact Prod.ext local_occurrence rfl
    · refine ⟨[], localType.2, ?_, .done rfl⟩
      change (HEPullStructuralComparison.family budget .ready Frame.empty repeated bad, localType.2) = _
      rw [rejected]
    · refine HEPullCast.Walk.selects (actual := good) (reached := importedType.2)
        (later := cursorOf importedType.1) ?_ ?_
      · change importedType = (.item (.type good) (cursorOf importedType.1), importedType.2)
        exact Prod.ext imported_occurrence rfl
      · refine ⟨[winningFrame], importedType.2, ?_, .next rfl (.done rfl)⟩
        change (HEPullStructuralComparison.family budget .ready Frame.empty repeated good, importedType.2) = _
        rw [accepted]

private theorem cast_entry :
    HEWorldCallModes.Enters Policy.ready site.caller value site.expected .cast := by
  have classified : Entry.Rel .reuse .active (.symbol "x") repeated .cast :=
    .cast (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (.symbol "x")
      (by simp [repeated, HEPullOpenCompoundControls.pair, Atom.atomType, Atom.symbolType, Atom.variableType])
      (Or.inl ⟨"x",rfl⟩) (by simp [Atom.unit])
  simpa only [HEWorldCallModes.Enters, site, Frame.read_empty, Policy.ready, value,
    Entry.Value.status, Entry.Value.erase] using classified

noncomputable def machine (budget : Limits) :=
  heWorldMachine environment.view environment.services environment.dispatch environment.lookup
    Policy.ready () environment.arguments (some (HEPullWorld.planner (reads budget)))

theorem open_compound_cast_publishes_its_reached_frame :
    ∃ depth work, ∀ d n, depth ≤ d → work ≤ n →
      let evaluator := machine ⟨8,d,n⟩
      ∃ (start last : Fired evaluator) (path : Quiver.Path start last),
        winningFrame.bindings = assigned b ∧ (winningFrame.read .ready (.var "t")).erase = b ∧
        Represents start (toWorldConfig initial) ∧
        Cell.control (.returning []) 0 ∈ labels Prod.fst last.present ∧
        observePath (publication evaluator) path = [(value, winningFrame)] ∧
        worldsOf (labels Prod.fst last.present) = {importedType.2} := by
  obtain ⟨depth, work, computes⟩ := reached_nonlinear_comparisons
  refine ⟨depth,work,fun d n enough workOK => ?_⟩
  let budget : Limits := ⟨8,d,n⟩
  obtain ⟨rejected, accepted⟩ := computes d n enough workOK
  have selected := reached_cast_selection budget rejected accepted
  obtain ⟨start, represented⟩ := exists_represents (toWorldConfig initial)
  have raised : Stateful.AtomRel environment () thread site.live site.scope value site.expected site.caller
      [(value, winningFrame)] importedType.2 (policy := .ready) (planning := some (HEPullWorld.planner (reads budget))) :=
    (HEPullWorld.recursive_cast_iff environment (reads budget) (fun _ _ _ => rfl) () .ready site.live site.scope
      value site.expected site.caller thread importedType.2 [(value, winningFrame)] cast_entry).mpr (by
        simp only [site, Frame.read_empty]
        refine ⟨.selected (.matched good winningFrame []), importedType.2, ?_, rfl, rfl⟩
        simpa only [site, value, x, Entry.Value.erase, reads, HERecursivePullControls.reads, id] using selected)
  have completed : initial.SourceRel environment .ready [(value,winningFrame)] importedType.2
      (planning := some (HEPullWorld.planner (reads budget))) :=
    ⟨[(value,winningFrame)], [(value,winningFrame)], importedType.2, .work raised, .nil _, rfl⟩
  obtain ⟨last, path, terminal, word, reached⟩ :=
    (he_world_completed_ordered_iff (policy := Policy.ready) environment represented
      [(value,winningFrame)] importedType.2 (some (HEPullWorld.planner (reads budget)))).mp completed
  exact ⟨start, last, path, winning_frame_exact.1, winning_frame_exact.2.1, represented, terminal, word, reached⟩

#print axioms reached_cast_selection
#print axioms open_compound_cast_publishes_its_reached_frame

end Mettapedia.Languages.MeTTa.SpaceTheory.HEOpenCompoundOnTransform

end
