module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEMachine
public import Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings
public import Mettapedia.Languages.MeTTa.HE.Eval
public import Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls
public import Mettapedia.Languages.MeTTa.HE.RetainedNativeDispatchControls
public import Mettapedia.Languages.MeTTa.PeTTa.StreamingOnTheStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.NamedDifferences.SyntaxSize
import all Mettapedia.Languages.MeTTa.HE.Eval
import all Mettapedia.Languages.MeTTa.HE.TypeCheck
import all Mettapedia.Languages.MeTTa.PeTTa.Unifying
import all Mettapedia.Languages.MeTTa.PeTTa.Streaming
import all Init.Data.Repr

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep

namespace NamedDifferences

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.HE (Space GroundedDispatch evalAtom Bindings)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings

namespace EffectfulLet

open Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls (World environment)
open Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.Quotation
  (letEntry letArgumentCut letReached letWorld authored_effectful_let)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Result)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Entry (Value)
open Mettapedia.Machines.ProgressObservation (observePath)
open MeTTaCalculus.OccurrenceCommits (labels)

set_option quotPrecheck false in
local notation "heDone" =>
  (fun (label : Bool) (frame : Frame) =>
    (show WorldConfiguration Bool World from ⟨letWorld, label, .returning [], [], [(.expression .active [], frame)]⟩))

/-- Both parts of the actual effectful execution lift, for any
declared view. The argument cut separates the written store from a
not-yet-entered body; only the suffix publishes the bound value. -/
theorem he_effectful_let_on_the_step {View : Type} [DecidableEq View]
    (view : World → View) (label : Bool) :
    let M := heWorldMachine environment.view environment.services environment.dispatch environment.lookup
      .unmarked label environment.arguments
    ∃ (frame : Frame) (first cut last : Fired M)
        (prepare : Quiver.Path first cut) (resume : Quiver.Path cut last),
      Represents first (toWorldConfig (letEntry label)) ∧
      Represents cut (toWorldConfig (letArgumentCut label)) ∧
      Represents last (toWorldConfig (heDone label frame)) ∧
      M.CutTrace (FramedMachine.worldCut view) prepare.length (toWorldConfig (letEntry label))
        (toWorldConfig (letArgumentCut label)) (observePath (worldPublication M view) prepare) ∧
      M.CutTrace (FramedMachine.worldCut view) resume.length (toWorldConfig (letArgumentCut label))
        (toWorldConfig (heDone label frame)) (observePath (worldPublication M view) resume) ∧
      frame.read .unmarked (.var "picked") = .expression .active [] := by
  intro M
  obtain ⟨frame, prepared, resumed, retained⟩ := authored_effectful_let label
  obtain ⟨first, represented⟩ := exists_represents (toWorldConfig (letEntry label))
  obtain ⟨cut, prepare, atCut, firstTrace⟩ :=
    he_world_source_lifts_cuts view environment.arguments represented prepared
  obtain ⟨last, resume, atEnd, lastTrace⟩ :=
    he_world_source_lifts_cuts view environment.arguments atCut
      (Mettapedia.Languages.MeTTa.HE.RecursiveExecution.Contextual.Stateful.source_to_finished resumed)
  exact ⟨frame, first, cut, last, prepare, resume, represented, atCut, atEnd, firstTrace, lastTrace, retained⟩

set_option quotPrecheck false in
local notation "unitVisible" =>
  (fun (label : Bool) (world : World) => decide (Atom.unit ∈ world label))

private theorem unit_not_initial (label : Bool) : unitVisible label letWorld = false := by
  cases label <;> decide +kernel

private theorem unit_reached (label : Bool) : unitVisible label (letReached label) = true := by
  simp [letReached]

/-- A world-sensitive reader distinguishes the real put/take interval
from its endpoint cut. The very same firing path under the answer-only
observer has exactly one event. This gives an observation criterion,
not permission to move a guard or erase a physical dependency. -/
theorem he_let_observer_boundary (label : Bool) :
    let M := heWorldMachine environment.view environment.services environment.dispatch environment.lookup
      .unmarked label environment.arguments
    let view := unitVisible label
    ∃ (frame : Frame) (first last : Fired M) (path : Quiver.Path first last),
      Represents first (toWorldConfig (letEntry label)) ∧
      Represents last (toWorldConfig (heDone label frame)) ∧
      let detailed := observePath (worldPublication M view) path
      detailed ≠ (reportCut (view letWorld) (view letWorld) (detailed.filterMap Prod.snd).head?).toList ∧
      observePath (worldPublication M (fun _ => ())) path = [((), some (.expression .active [], frame))] := by
  intro M view
  obtain ⟨frame, first, cut, last, prepare, resume, represented, _atCut, atEnd, front, tail, _⟩ :=
    he_effectful_let_on_the_step view label
  let path := prepare.comp resume
  let detailed := observePath (worldPublication M view) path
  have together : M.CutTrace (FramedMachine.worldCut view) (prepare.length + resume.length)
      (toWorldConfig (letEntry label)) (toWorldConfig (heDone label frame)) detailed := by
    unfold detailed path
    rw [Mettapedia.Machines.ProgressObservation.observePath_comp]
    exact Mettapedia.GSLT.Ultrainfinite.Route.ObservedTrace.comp _ front tail
  have headSeen : observePath (worldPublication M view) prepare ≠ [] := by
    intro none
    have reached := (M.worldCut_readouts view front).1
    rw [none, List.foldl_nil] at reached
    exact Bool.false_ne_true ((unit_not_initial label).symm.trans (reached.trans (unit_reached label)))
  have tailSeen : observePath (worldPublication M view) resume ≠ [] := by
    intro none
    have reached := (M.worldCut_readouts view tail).1
    rw [none, List.foldl_nil] at reached
    exact (show true ≠ false by decide)
      ((unit_reached label).symm.trans (reached.trans (unit_not_initial label)))
  have long : 1 < detailed.length := by
    have a := List.length_pos_iff.mpr headSeen
    have b := List.length_pos_iff.mpr tailSeen
    simp only [detailed, path, Mettapedia.Machines.ProgressObservation.observePath_comp, List.length_append]
    omega
  have packets : detailed.filterMap Prod.snd = [(.expression .active [], frame)] :=
    (M.worldCut_readouts view together).2.symm
  have erased := coarsen_worldPublication_path view (fun _ => ()) represented path
  change coarsenCuts (fun _ => ()) (view letWorld) detailed =
    observePath (worldPublication M (fun _ => ())) path at erased
  rw [coarsenCuts_unit, packets] at erased
  exact ⟨frame, first, last, path, represented, atEnd,
    fun single => (Nat.not_le_of_lt long) ((M.worldCut_endpoint_iff view together).mp single), erased.symm⟩

open Mettapedia.Languages.MeTTa.PeTTa.StreamingOnTheStep

set_option quotPrecheck false in
local notation "marker" =>
  (show Atom from app "let-marker" [.symbol "seen"])
set_option quotPrecheck false in
local notation "pettaWritten" =>
  (show Atom from app "let" [.var "picked", app "add-atom" [.symbol "&self", marker],
    app "match" [.symbol "&self", app "let-marker" [.var "tag"], app "reached" [.var "picked", .var "tag"]]])
set_option quotPrecheck false in
local notation "pettaNoAnswer" =>
  (show Atom from app "let" [.var "none", app "match" [.symbol "&self", app "let-marker" [.symbol "absent"], .symbol "ignored"],
    app "add-atom" [.symbol "&self", .symbol "wrong-body"]])
set_option quotPrecheck false in
local notation "pettaAckAsKey" =>
  (show Atom from app "let" [.var "picked", app "add-atom" [.symbol "&self", Atom.unit],
    app "match" [.symbol "&self", .var "picked", app "let" [.var "released",
      app "remove-atom" [.symbol "&self", .var "picked"], .var "picked"]]])
set_option quotPrecheck false in
local notation "pettaAcknowledgment" =>
  (show Atom from app "reached" [Effects.boolean true, .symbol "seen"])

inductive LetProbe where
  | observeWrite | noAnswer | ackAsKey

set_option quotPrecheck false in
local notation "pettaEntry" =>
  (fun probe : LetProbe => (show Streaming.State from match probe with
  | .observeWrite => Streaming.enter {state := NamedSpaces.Store.new [] []} pettaWritten
  | .noAnswer => Streaming.enter {state := NamedSpaces.Store.new [marker] []} pettaNoAnswer
  | .ackAsKey => Streaming.enter {state := NamedSpaces.Store.new [] []} pettaAckAsKey))

set_option quotPrecheck false in
local notation "letSteps" =>
  (fun probe : LetProbe => (show Nat from match probe with
  | .observeWrite => 31
  | .noAnswer => 5
  | .ackAsKey => 16))

set_option quotPrecheck false in
local notation "viewCore" =>
  (fun world : Streaming.World => world.state.core)
set_option quotPrecheck false in
local notation "visibleCut" =>
  (fun row : List Atom × Option Unifying.Answer =>
    (row.1, row.2.map (fun answer => Unifying.resolve answer.bindings answer.value)))

set_option quotPrecheck false in
local notation "letWord" =>
  (fun probe : LetProbe => (show List (List Atom × Option Atom) from match probe with
  | .observeWrite => [([marker], none), ([marker], some pettaAcknowledgment)]
  | .noAnswer => []
  | .ackAsKey => [([Atom.unit], none)]))

set_option quotPrecheck false in
local notation "letVisible" =>
  (fun probe : LetProbe => (show List Atom × List Atom from match probe with
  | .observeWrite => ([marker], [pettaAcknowledgment])
  | .noAnswer => ([marker], [])
  | .ackAsKey => ([Atom.unit], [])))

set_option maxHeartbeats 1000000 in
private theorem petta_completed (probe : LetProbe) :
    let last := Streaming.advance noProgram (letSteps probe) (pettaEntry probe)
    last.agenda = [] ∧ (last.world.state.core, Streaming.values last) = letVisible probe := by
  cases probe <;> cbv

set_option maxHeartbeats 1000000 in
private theorem petta_effect_word (probe : LetProbe) :
    (cutWord noProgram viewCore (letSteps probe) (pettaEntry probe)).map visibleCut = letWord probe := by
  cases probe <;> cbv

/-- The PeTTa reader observes the new row and binds the Boolean
acknowledgment. A completed no-answer operand never executes its body.
Using the Boolean acknowledgment as a key finds no unit, so the write
survives. All three runs have checked terminal and world observations. -/
theorem petta_effectful_let_on_the_step (probe : LetProbe) :
    let finished := Streaming.advance noProgram (letSteps probe) (pettaEntry probe)
    ∃ (first last : Fired (machine noProgram)) (path : Quiver.Path first last),
      Represents first (configOf (pettaEntry probe)) ∧
      Represents last (configOf finished) ∧
      finished.agenda = [] ∧ (finished.world.state.core, Streaming.values finished) = letVisible probe ∧
      (observePath (streamedWorld noProgram viewCore) path).map visibleCut = letWord probe ∧
      (observePath (streamedWorld noProgram (fun _ => ())) path).filterMap
        (fun cut => cut.2.map (fun answer => Unifying.resolve answer.bindings answer.value)) = (letVisible probe).2 := by
  intro finished
  obtain ⟨first, represented⟩ := exists_represents (configOf (pettaEntry probe))
  obtain ⟨last, path, _, reached, word⟩ :=
    advance_world_stream_lifts noProgram viewCore (letSteps probe) represented
  obtain ⟨terminal, visible⟩ := petta_completed probe
  have cuts : (observePath (streamedWorld noProgram viewCore) path).map visibleCut = letWord probe := by
    rw [word, petta_effect_word]
  refine ⟨first, last, path, represented, reached, terminal, visible, cuts, ?_⟩
  have projected := coarsen_streamedWorld_path noProgram viewCore (fun _ => ()) represented path
  have packets := coarsenCuts_answers (fun _ : List Atom => ()) (viewCore (pettaEntry probe).world)
    (observePath (streamedWorld noProgram viewCore) path)
  rw [projected] at packets
  have readPackets := congrArg (List.map (fun answer : Unifying.Answer =>
    Unifying.resolve answer.bindings answer.value)) packets
  have cutPackets := congrArg (List.filterMap Prod.snd) cuts
  simp only [List.filterMap_map, Function.comp_apply] at cutPackets
  simp only [List.map_filterMap] at readPackets
  exact readPackets.trans (cutPackets.trans (by cases probe <;> rfl))

end EffectfulLet

end NamedDifferences

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
