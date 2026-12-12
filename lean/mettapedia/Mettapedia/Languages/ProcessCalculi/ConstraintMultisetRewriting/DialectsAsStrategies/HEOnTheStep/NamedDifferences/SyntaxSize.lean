module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEMachine
public import Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings
public import Mettapedia.Languages.MeTTa.HE.Eval
public import Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls
public import Mettapedia.Languages.MeTTa.HE.RetainedNativeDispatchControls
public import Mettapedia.Languages.MeTTa.PeTTa.StreamingOnTheStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.NamedDifferences.CapturedMatch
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

namespace SyntaxSize

open Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls (World)
open Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.ExpressionSize
  (environment size counted expression_size_counts DataOnly)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Result)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Entry (Value)
open Mettapedia.Machines.ProgressObservation (observePath)
open MeTTaCalculus.OccurrenceCommits (labels)

def seen (value : Atom) : Atom := app "seen" [value]
def collectSeen : Atom := app "collapse" [app "match" [.symbol "&self", seen (.var "z"), .var "z"]]
def rawSize : Atom := size collectSeen

set_option quotPrecheck false in
local notation "heEntry" =>
  (fun (world : World) (label : Bool) =>
    (show WorldConfiguration Bool World from
      ⟨world, label, .work (.atom [] [] (Value.ofAtom rawSize) Atom.undefinedType Frame.empty), [], []⟩))

/-- HE completes the authored expression-demand application on the
step. Its semantic result is the length of the held syntax; the space
world is unchanged, and a terminal control is required. -/
theorem held_size_on_the_step (world : World) (label : Bool) (data : DataOnly world label) :
    let M := heWorldMachine environment.view environment.services environment.dispatch environment.lookup
      .unmarked label environment.arguments
    ∃ (first last : Fired M) (path : Quiver.Path first last),
      Represents first (toWorldConfig (heEntry world label)) ∧
      Cell.control (.returning []) 0 ∈ labels Prod.fst last.present ∧
      observePath (publication M) path = [(counted 2, Frame.empty)] ∧
      worldsOf (labels Prod.fst last.present) = {world} := by
  intro M
  obtain ⟨first, represented⟩ := exists_represents (toWorldConfig (heEntry world label))
  have derived : (heEntry world label).SourceRel environment .unmarked [(counted 2, Frame.empty)] world := by
    refine ⟨_, _, _, .work ?_, .nil _, rfl⟩
    exact expression_size_counts world label [.symbol "collapse", app "match" [.symbol "&self", seen (.var "z"), .var "z"]] data
  obtain ⟨last, path, terminal, word, reached⟩ :=
    (he_world_completed_ordered_iff (policy := .unmarked) environment represented _ _).mp derived
  exact ⟨first, last, path, represented, terminal, word, reached⟩

open Mettapedia.Languages.MeTTa.PeTTa.StreamingOnTheStep

def copies (three : Bool) : List Atom :=
  if three then List.replicate 3 (seen (.symbol "same")) else []

def pettaEntry (three : Bool) (source : Atom) : Streaming.State :=
  Streaming.enter { state := NamedSpaces.Store.new (copies three) [] } source

set_option quotPrecheck false in
local notation "readWorld" =>
  (fun world : Streaming.World => world.state.core)
set_option quotPrecheck false in
local notation "cutValues" =>
  (fun cut : List Atom × Option Unifying.Answer =>
    (cut.1, cut.2.map (fun answer => Unifying.resolve answer.bindings answer.value)))

set_option quotPrecheck false in
local notation "sizeBudget" =>
  (fun three : Bool => (if three then 18 else 12 : Nat))

/-- PeTTa actually evaluates the same caller operand, including its
collection boundary. Duplicates are counted as separate occurrences. -/
theorem source_petta_size (three : Bool) :
    let final := Streaming.advance noProgram (sizeBudget three) (pettaEntry three rawSize)
    final.agenda = [] ∧ final.world.state.core = copies three ∧
      Streaming.values final = [(counted (copies three).length).erase] := by
  cases three <;> cbv

theorem petta_size_world_word (three : Bool) :
    (cutWord noProgram readWorld (sizeBudget three) (pettaEntry three rawSize)).map cutValues =
      [(copies three, some (counted (copies three).length).erase)] := by
  cases three <;> cbv

/-- Lift the actual PeTTa entry through the query, collection and
strict size call. The journal emits one count, not the quoted syntax
and not a deduplicated answer count. -/
theorem eager_size_on_the_step (three : Bool) :
    ∃ (first last : Fired (machine noProgram)) (path : Quiver.Path first last),
      Represents first (configOf (pettaEntry three rawSize)) ∧
      Represents last (configOf (Streaming.advance noProgram (sizeBudget three) (pettaEntry three rawSize))) ∧
      (observePath (streamedWorld noProgram readWorld) path).map cutValues =
        [(copies three, some (counted (copies three).length).erase)] := by
  obtain ⟨first, represented⟩ := exists_represents (configOf (pettaEntry three rawSize))
  obtain ⟨last, path, _, reached, observed⟩ :=
    advance_world_stream_lifts noProgram readWorld (sizeBudget three) represented
  exact ⟨first, last, path, represented, reached, by rw [observed, petta_size_world_word]⟩

set_option quotPrecheck false in
local notation "item" =>
  (fun n : Nat => (show Atom from app "item" [.grounded (.int n)]))
set_option quotPrecheck false in
local notation "mark" =>
  (fun n : Nat => (show Atom from seen (.grounded (.int n))))
set_option quotPrecheck false in
local notation "inputs" =>
  (show List Atom from [item 1, item 2])
set_option quotPrecheck false in
local notation "effectful" =>
  (show Atom from app "collapse" [app "match" [.symbol "&self", app "item" [.var "x"],
    app "let" [.var "ack", app "add-atom" [.symbol "&self", seen (.var "x")], rawSize]]])
set_option quotPrecheck false in
local notation "effectEntry" =>
  (show Streaming.State from Streaming.enter { state := NamedSpaces.Store.new inputs [] } effectful)
set_option quotPrecheck false in
local notation "collectedCounts" =>
  (show Atom from .expression [.grounded (.int 1), .grounded (.int 2)])

/-- In the PeTTa source each template writes and then really counts
the current view. The outer collector finishes with both counts and
keeps both writes in its shared world. -/
theorem source_effectful_size :
    let last := Streaming.advance noProgram 61 effectEntry
    last.agenda = [] ∧ last.world.state.core = inputs ++ [mark 1, mark 2] ∧
      Streaming.values last = [collectedCounts] := by cbv

private theorem effectful_word :
    (cutWord noProgram readWorld 61 effectEntry).map cutValues =
      [(inputs ++ [mark 1], none), (inputs ++ [mark 1, mark 2], none),
        (inputs ++ [mark 1, mark 2], some collectedCounts)] := by cbv

theorem effectful_size_on_the_step :
    ∃ (first last : Fired (machine noProgram)) (path : Quiver.Path first last),
      Represents first (configOf effectEntry) ∧
      Represents last (configOf (Streaming.advance noProgram 61 effectEntry)) ∧
      (observePath (streamedWorld noProgram readWorld) path).map cutValues =
        [(inputs ++ [mark 1], none), (inputs ++ [mark 1, mark 2], none),
          (inputs ++ [mark 1, mark 2], some collectedCounts)] := by
  obtain ⟨first, represented⟩ := exists_represents (configOf effectEntry)
  obtain ⟨last, path, _, reached, observed⟩ :=
    advance_world_stream_lifts noProgram readWorld 61 represented
  exact ⟨first, last, path, represented, reached, by rw [observed, effectful_word]⟩

end SyntaxSize


end NamedDifferences

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
