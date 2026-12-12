module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationOrbitPort
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationOrbitPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELookupBatchCode
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HELookupBatchCode
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECertifiedMachineTrace
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HECertifiedMachineTrace
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursor
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursor
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEInvocationEntry
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEInvocationEntry

/-!
# Run both sharing choices through the HE machine

The source permits the two equations to choose the same fresh variable, or different ones.
Their bodies run on the common machine with the same start state and rule list. An earlier
observation is part of the retained name interface, even when this query cannot see it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationOrbitPort.Examples

open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Result)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (EquationWork)
open Mettapedia.Languages.MeTTa.HE (Bindings)
open Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation (specBindingVars)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open HECheckedLookupPort (Batch)
open HEInvocationEntry (Input Request)
open HELookupBatchCode (Compiled compileKnown)
open HESnapshotExamples (World env code)
open Rows (answers matcher)

def initial : World :=
  (fun inside => if inside then
    [.expression [.symbol "=", .symbol "a", .var "x"],
     .expression [.symbol "=", .symbol "a", .var "y"]] else [], [])

def query : Input := ⟨[], [], .symbol "a", Frame.empty⟩
private def lookup : Request := .invoke query (.raw none)
def exposed : Result := (.var "earlier", query.frame)
def previous : List String := HEWorldStepRenaming.TraceExtension.traceNames [[exposed]]
abbrev Batches := List (Batch (env.view initial true) query (.raw none))

def checked (fuel : Nat) : Option Batches :=
  compile (env.view initial true) query (.raw none) previous fuel

theorem exhausted_cannot_claim_no_match : (checked 0).isNone = true := by
  have refused := HE.EquationOrbitCatalogue.zero_declines
    (problem := problem (env.view initial true) query (.raw none) previous) 0
    (left := .symbol "a") (right := .var "x") rfl
  unfold checked compile
  split
  · rfl
  · rename_i frontiers found
    rw [refused] at found
    cases found

private theorem ordinary : NonGroundedCallRel env.dispatch query.value.erase := by
  simp [NonGroundedCallRel, Minimal.HostCall, Minimal.embeddedInstruction, query, env,
    Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.environment, Entry.Value.erase]

private def selected (a b : String) : Option (Batch (env.view initial true) query (.raw none)) :=
  (checked 8).bind fun batches => batches.find? (fun batch => batch.val.map EquationWork.body == [.var a, .var b])

#guard ((selected "earlier" "earlier").map fun batch => batch.val.map EquationWork.position) == some [0, 1]
#guard ((selected "earlier" "y").map fun batch => batch.val.map EquationWork.position) == some [0, 1]

private def focus : HEFocused.Focus Bool World := ⟨initial, true, .work lookup.task, [], [], [exposed]⟩
private def source : WorldConfiguration Bool World := HEFocused.restore focus
private def start : Store Expr := ⟨[(0, HEControlOnTransform.encodeFocus code focus)], 1⟩

private def prepare (a b : String) : Option (Compiled code env .unmarked) :=
  (selected a b).bind fun batch => compileKnown code env .unmarked initial true query none batch 8 ordinary

private def finish (results : List Result) : Store Expr :=
  ⟨[(12, HEControlOnTransform.encodeFocus code ⟨initial, true, .returning [], [], [], exposed :: results⟩)], 13⟩

private def run (program : Compiled code env .unmarked) :=
  let reads := answers (FinitePortQueries.distinctPoints program.offers)
  FiringSchedule.follow (FiringCursor.ordinary matcher reads HEControlOnTransform.rules)
    512 (fun _ => true) (List.replicate 12 .publish) (.run 12 start)

private def publishes (program : Compiled code env .unmarked) (a b : String) : Bool :=
  let driven := run program
  match driven.rest with
  | .run 0 complete =>
    driven.todo.isEmpty && driven.effects.length == 12 && complete == finish program.produced &&
      (program.produced.map fun result => result.1.erase) == [.var a, .var b]
  | _ => false

#guard ((prepare "earlier" "earlier").map fun compiled => publishes compiled "earlier" "earlier") == some true
#guard ((prepare "earlier" "y").map fun compiled => publishes compiled "earlier" "y") == some true

private theorem startWellFormed : start.WellFormed := by constructor <;> simp [start]
private theorem sourceShows : Rows.bagOf start = {HEControlOnTransform.encodeFocus code (HEFocused.focus source)} := rfl

private def certificate (program : Compiled code env .unmarked) : Bool :=
  let service := answers (FinitePortQueries.distinctPoints program.offers)
  let residual := SpecializedAsks.compile matcher service (fun _ => false) []
  let target := HEFocused.restore ⟨initial, true, .returning [], [], [], exposed :: program.produced⟩
  (HECertifiedMachineTrace.certifyTo env .unmarked code program.offers residual 12 512 (List.replicate 12 .publish)
    (fun _ => true) start source target startWellFormed sourceShows rfl).isSome

#guard ((prepare "earlier" "earlier").map certificate) == some true
#guard ((prepare "earlier" "y").map certificate) == some true

def liveInput : Input := { query with live := [.var "earlier"] }

theorem a_live_name_cannot_be_captured (batch : Batch (env.view initial true) liveInput (.raw none)) :
    ∀ work ∈ batch.val, work.body ≠ .var "earlier" := by
  intro work found capture
  let request := problem (env.view initial true) liveInput (.raw none) previous
  have full : request.Full batch.val := batch.property
  have held : "earlier" ∈ request.visible := (HE.EquationScope.mem_visibleNames_iff ..).mpr
    (.inr (.inl ⟨.var "earlier", by simp [request, problem, liveInput, HEInvocationEntry.Mode.protect, query],
      .var "earlier"⟩))
  apply HE.EquationOrbitCatalogue.instances_avoid_visible full found held
  simp [HE.EquationOrbitRows.syntaxNames, capture, HE.Spec.Type.Presentation.TypeSubst.typeVars]

#guard ((compile (env.view initial true) liveInput (.raw none) previous 8).map fun batches =>
  batches.all fun batch => batch.val.all fun work => !(work.body == .var "earlier")) == some true

private def tree (name : String) (arg : Atom) : Atom := .expression [.symbol name, arg]

private def goalLeft : Atom := .expression [.var "x", .var "y"]
private def growThenClash : Atom := .expression [tree "F" (.var "y"), tree "G" (.var "x")]
private def growThenSolve : Atom := .expression [tree "F" (.var "y"), .symbol "value"]
private def mentionedOnly : Bindings := Bindings.empty.addEquality "unassigned" "unassigned"

private def viable (q : Atom) (fuel : Nat) : Option Bool :=
  (HE.CheckedEquationDecision.check goalLeft q mentionedOnly fuel).map fun verdict =>
    match verdict with
    | .hit .. => true
    | .miss .. => false

#guard viable growThenClash 2 == none
#guard viable growThenClash 32 == some false
#guard viable growThenSolve 32 == some true

private def solvedRecord : Option Bool := do
  let .hit output _ ← HE.CheckedEquationDecision.check goalLeft growThenSolve mentionedOnly 32 | some false
  return output.assignments.lookup "x" == some (tree "F" (.symbol "value")) &&
    (specBindingVars output).contains "unassigned"

#guard solvedRecord == some true

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationOrbitPort.Examples
