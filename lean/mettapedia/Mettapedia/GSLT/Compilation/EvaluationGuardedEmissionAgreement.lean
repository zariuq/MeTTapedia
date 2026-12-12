module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedEmittedRoot
import all Mettapedia.GSLT.Compilation.EvaluationGuardedEmittedRoot
public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameTransitions
import all Mettapedia.GSLT.Compilation.EvaluationGuardedFrameTransitions

/-! # Agreement at a guarded terminal instruction

After the requested operands have arrived, the controller consults the
source root menu. The installed root stage has the same successors in
the wire representation of its continuation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
open Mettapedia.OSLF.MeTTaIL Syntax
open Control.LocalStrategy (Item inspect Offer)
open ConstructorEquality (Object)
open ConstructorEquality.Wire (signature)
open Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames (finishes)
open private childResult from Mettapedia.GSLT.Compilation.EvaluationGuardedEmittedRoot

private theorem terminal_results {p mode} (h : Physical.Header) {t : Pattern} {stack : List Saved} (root : String)
    {f : Finishes p mode (decision p mode t [.root] stack)}
    (read : finishes p mode h.sort t [.root] stack = .ok f)
    (admitted : EvaluationPremiseMachine.Admitted p.presentation) :
    f.exits.nodes.map (State.wire root) =
      (rootOccurrences p h.sort t (stackWire root stack)).map (fun r => r.2.2) ++
        (if (p.interface.roots t).isEmpty && p.interface.accepts mode t then
          [(State.ret h.sort t stack).wire root] else []) := by
  have closed : p.interface.closed t = true := rfl
  cases answers : p.interface.roots t with
  | nil =>
    have guest : EvaluationPremiseMachine.run (EvaluationPremiseMachine.table p.presentation) t = [] :=
      (p.source.roots.run_eq_ordinary admitted t).symm.trans answers
    cases ready : p.interface.accepts mode t with
    | true =>
      have observation : inspect p.interface mode t [.root] = .value := by simp [inspect,answers,closed,ready]
      unfold finishes at read
      split at read <;> try
        (rename_i wrong; rw [observation] at wrong; contradiction)
      cases read
      simp [rootOccurrences,guest,Exits.nodes]
    | false =>
      have observation : inspect p.interface mode t [.root] = .stuck := by simp [inspect,answers,closed,ready]
      unfold finishes at read
      split at read <;> try
        (rename_i wrong; rw [observation] at wrong; contradiction)
      cases read
      simp [rootOccurrences,guest,Exits.nodes]
  | cons first more =>
    have observation : inspect p.interface mode t [.root] = .root first more := by
      simp [inspect,answers]
    have guest : EvaluationPremiseMachine.run (EvaluationPremiseMachine.table p.presentation) t = first :: more :=
      (p.source.roots.run_eq_ordinary admitted t).symm.trans answers
    unfold finishes at read
    split at read
    · rename_i wrong
      rw [observation] at wrong
      contradiction
    · rename_i a rest observed
      rw [observation] at observed
      cases observed
      cases read
      simp [rootOccurrences,placeRoot,guest,Exits.nodes,State.wire,namedReceipt,childResult,List.map_map,Function.comp_def]
    all_goals
      rename_i wrong
      rw [observation] at wrong
      contradiction

/-- Every step of the installed root stage goes to exactly one wire image
authorized by the source controller's terminal instruction. A ready
source root returns once on a closed miss. -/
theorem _root_.Mettapedia.GSLT.Compilation.ClosedPremises.Installation.Installed.root_matches_finish
    {p mode packet} (installed : Installation.Installed p mode packet)
    {h : Physical.Header} (linked : h ∈ installed.service.links)
    {site : NativeRootFallback.Site p mode h.label}
    (selected : NativeRootFallback.site p mode h.label = .ok site)
    (xs : List Pattern) (typed : Object (signature p.presentation) h.sort (.apply h.label xs))
    (ready : p.interface.accepts mode (.apply h.label xs) = true)
    (root : String) (stack : List Saved) {f : Finishes p mode (decision p mode (.apply h.label xs) [.root] stack)}
    (read : finishes p mode h.sort (.apply h.label xs) [.root] stack = .ok f) :
    successors p packet installed.service.links (.apply site.stage [.apply h.label xs,stackWire root stack]) =
      (f.exits.nodes.map (State.wire root)).toFinset := by
  rw [installed.root_successors linked selected xs typed,terminal_results h root read installed.service.program.admitted]
  cases answers : p.interface.roots (.apply h.label xs) with
  | nil =>
    have raw : EvaluationPremiseMachine.run (EvaluationPremiseMachine.table p.presentation) (.apply h.label xs) = [] :=
      (p.source.roots.run_eq_ordinary installed.service.program.admitted _).symm.trans answers
    simp [rootResults,rootOccurrences,raw,ready,State.wire]
  | cons first more =>
    have raw : EvaluationPremiseMachine.run (EvaluationPremiseMachine.table p.presentation) (.apply h.label xs) = first :: more :=
      (p.source.roots.run_eq_ordinary installed.service.program.admitted _).symm.trans answers
    simp [rootResults,raw]

/-- When a head has no value reading, a terminal root's empty menu is
blocking. Its installed hit rows have the same next states, including the
absence of a return in the empty case. -/
theorem ordinary_matches_finish {p mode packet} (installed : Installation.Installed p mode packet)
    (h : Physical.Header) (stage : String) (xs : List Pattern)
    (typed : Object (signature p.presentation) h.sort (.apply h.label xs))
    (valueTest : p.interface.accepts mode (.apply h.label xs) = false)
    (root : String) (stack : List Saved) {f : Finishes p mode (decision p mode (.apply h.label xs) [.root] stack)}
    (read : finishes p mode h.sort (.apply h.label xs) [.root] stack = .ok f)
    (count : (packet.table.rows.filter (fun r => (EvaluationMachineLowering.Administration.ControlShape.first stage h.label).admits r.left)).length =
      (p.presentation.rewrites.filter (Control.LocalStrategy.candidateAt h.label)).length)
    (pairs : ((p.presentation.rewrites.filter (Control.LocalStrategy.candidateAt h.label)).zip
      (packet.table.rows.filter (fun r => (EvaluationMachineLowering.Administration.ControlShape.first stage h.label).admits r.left))).all
        (fun (r,w) => Installation.hit stage h.sort r w) = true) :
    successors p packet installed.service.links (.apply stage [.apply h.label xs,stackWire root stack]) =
      (f.exits.nodes.map (State.wire root)).toFinset := by
  have exact_ := ordered_ordinary_root installed h stage xs typed (stackWire root stack) count pairs
  have states := congrArg (List.map (fun r : RootReceipt => r.2.2)) exact_
  rw [terminal_results h root read installed.service.program.admitted]
  simp only [valueTest,Bool.and_false,Bool.false_eq_true,ite_false,List.append_nil]
  unfold successors
  simpa only [List.map_map,Function.comp_def,namedReceipt,childResult] using congrArg List.toFinset states

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
