module

public import Mettapedia.CognitiveArchitecture.GreenhouseHistory
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Engine

/-! # Two controllers built from ordinary rho sends and receives

Each circuit has two inputs for a lamp signal and two distinct output
ports for activating a valve. All four channel names are quotes of closed
processes. Wiring the continuations implements the two greenhouse tasks.
A visible valve is a top-level output on one of the designated valve ports.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.GreenhouseRho
open GreenhouseHistory
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus

def zero : Pattern := .apply "PZero" []
def pulse (channel : Pattern) : Pattern := .apply "POutput" [channel,zero]
def nextName (channel : Pattern) : Pattern := .apply "NQuote" [pulse channel]

def cuePort : Bed → Pattern
  | .west => .apply "NQuote" [zero]
  | .east => nextName (.apply "NQuote" [zero])

def valvePort : Bed → Pattern
  | .west => nextName (cuePort .east)
  | .east => nextName (nextName (cuePort .east))

def wire (lamp valve : Bed) : Pattern :=
  .apply "PInput" [cuePort lamp, .lambda none (pulse (valvePort valve))]

/-- Route each lamp port to its own installed valve continuation. -/
def wired (westOutput eastOutput marked : Bed) (partners : List Pattern := []) : Pattern :=
  .collection .hashBag (pulse (cuePort marked) :: wire .west westOutput :: wire .east eastOutput :: partners) none

def circuit (task : Task) (marked : Bed) (partners : List Pattern := []) : Pattern :=
  match task with
  | .irrigate => wired .west .east marked partners
  | .protect => wired .east .west marked partners

def visible (p : Pattern) : List Bed :=
  match p with
  | .collection .hashBag terms none => terms.filterMap fun term => do
    let (channel, _) ← Engine.matchOutput term
    if channel == valvePort .west then return .west
    if channel == valvePort .east then return .east
    none
  | _ => []

/-- Exactly one top-level communication, displaying exactly the requested
valve at the destination. The observation tests both valve ports. -/
theorem one_comm (task : Task) (marked : Bed) :
    (Engine.reduceStep (circuit task marked) 1).map visible = [[plan task marked]] := by
  cases task <;> cases marked <;> decide

/-- Every subprocess offered by the circuit is a prefix. Searching more
deeply cannot introduce another firing from this initial configuration. -/
theorem frontier_at_positive_depth (task : Task) (marked : Bed) (depth : ℕ) :
    Engine.reduceStep (circuit task marked) (depth + 1) = Engine.reduceStep (circuit task marked) 1 := by
  cases depth <;> cases task <;> rfl

theorem rho_realizes_task (task : Task) (marked opened : Bed) (depth : ℕ) :
    (∃ dst ∈ Engine.reduceStep (circuit task marked) (depth + 1), visible dst = [opened]) ↔
      succeeds task marked opened := by
  rw [frontier_at_positive_depth, unique_plan, ← List.mem_map, one_comm]
  simp

/-- Each observed action is witnessed by a reduction in the rho relation. -/
theorem reduces_to_planned_valve (task : Task) (marked : Bed) :
    ∃ dst, Nonempty (Reduction.Reduces (circuit task marked) dst) ∧ visible dst = [plan task marked] := by
  obtain ⟨dst,mem,read⟩ := (rho_realizes_task task marked _ 0).mpr ((unique_plan ..).mpr rfl)
  exact ⟨dst,Engine.reduceStep_sound _ _ 1 mem,read⟩

/-- Two possible stable wirings are known in advance. Use the result of a
single intervention to route the next cue toward a desired physical output. -/
def calibratedCue (tested observed desired : Bed) : Bed :=
  if tested = observed then desired else desired.other

/-- On a fresh instance of the same installed wiring, even a new desired bed
is reached after seeing the outcome of one earlier intervention. -/
theorem one_probe_suffices (task : Task) (tested observed desired : Bed)
    (probe : ∃ dst ∈ Engine.reduceStep (circuit task tested) 1, visible dst = [observed]) :
    let cue := calibratedCue tested observed desired
    (Engine.reduceStep (circuit task cue) 1).map visible = [[desired]] ∧
      ∃ dst, Nonempty (Reduction.Reduces (circuit task cue) dst) ∧ visible dst = [desired] := by
  dsimp only
  have observedEq := (unique_plan ..).mp ((rho_realizes_task task tested observed 0).mp probe)
  subst observed
  have directs : plan task (calibratedCue tested (plan task tested) desired) = desired := by
    cases task <;> cases tested <;> cases desired <;> rfl
  obtain ⟨dst, step, read⟩ := reduces_to_planned_valve task (calibratedCue tested (plan task tested) desired)
  exact ⟨(one_comm ..).trans (by rw [directs]), ⟨dst,step,read.trans (congrArg (fun b => [b]) directs)⟩⟩

/-- If a stuck-west wiring is also possible, the west probe has the same
outcome on two circuits whose east probes disagree. No predictor reading
just the west probe's valve observations can get the east outcome on both. -/
theorem one_probe_insufficient_with_stuck_valve :
    ¬ ∃ predict : List (List Bed) → List (List Bed), ∀ eastOutput : Bed,
      predict ((Engine.reduceStep (wired .west eastOutput .west) 1).map visible) =
        (Engine.reduceStep (wired .west eastOutput .east) 1).map visible := by
  rintro ⟨predict,reliable⟩
  have normal : predict [[.west]] = [[.east]] := reliable .east
  have stuck : predict [[.west]] = [[.west]] := reliable .west
  cases normal.symm.trans stuck

/-- A single-use process at the stocked valve can take its pulse. An
unstocked valve has no such partner. Both cases use the same COMM rule. -/
def supplied (task : Task) (marked stocked : Bed) : Pattern :=
  let inlet : Pattern := .apply "PInput" [valvePort stocked, .lambda none zero]
  circuit task marked [inlet]

/-- Continuation has an operational stake: exactly one further communication
is available after routing to the stocked valve, and none otherwise. -/
theorem second_communication_count (task : Task) (marked stocked : Bed) :
    ((Engine.reduceStep (supplied task marked stocked) 1).flatMap
      (fun dst => Engine.reduceStep dst 1)).length = (if plan task marked = stocked then 1 else 0) := by
  cases task <;> cases marked <;> cases stocked <;> decide

theorem two_reductions_at_stock (task : Task) (marked : Bed) :
    ∃ mid dst, Nonempty (Reduction.Reduces (supplied task marked (plan task marked)) mid) ∧
      Nonempty (Reduction.Reduces mid dst) := by
  let src := supplied task marked (plan task marked)
  have size : ((Engine.reduceStep src 1).flatMap (fun dst => Engine.reduceStep dst 1)).length = 1 := by
    simpa [src] using second_communication_count task marked (plan task marked)
  obtain ⟨dst,mem⟩ := List.exists_mem_of_ne_nil
    ((Engine.reduceStep src 1).flatMap (fun dst => Engine.reduceStep dst 1))
    (fun empty => by rw [empty] at size; contradiction)
  obtain ⟨mid,head,tail⟩ := List.mem_flatMap.mp mem
  exact ⟨mid,dst,Engine.reduceStep_sound _ _ 1 head,Engine.reduceStep_sound _ _ 1 tail⟩

end Mettapedia.CognitiveArchitecture.GreenhouseRho
