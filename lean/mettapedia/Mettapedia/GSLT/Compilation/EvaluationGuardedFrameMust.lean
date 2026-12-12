module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedRouteCoverage
public import Mettapedia.GSLT.Compilation.EvaluationGuardedReadiness

import all Mettapedia.GSLT.Compilation.EvaluationGuardedRouteCoverage
import all Mettapedia.GSLT.Compilation.EvaluationGuardedReadiness
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Certifying universal evaluation through saved frames

The first check certifies the native graph's successor menus against the
whole emitted language. The frame check then compares every such menu
with a segment of the original refocusing machine. At genuine source
moves the matched source run advances. Native publication and return
rows that merely preserve the source point have decreasing rank.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.InevitableObservation
open Mettapedia.Machines.Refocusing (Configuration)

structure Vertex (p : Program) (mode root : String) (g : Graph) (w : Pattern) where
  state : State
  read : readState p mode root w = .ok state
  wire : state.wire root = w
  route : Route p mode state
  routed : Frames.route p mode state = .ok route
  menu : g.next w = (route.exits.nodes.map (State.wire root)).toFinset
  shifted : ∀ s ∈ route.exits.nodes, readState p mode root (s.wire root) = .ok s

def readVertex (p : Program) (mode root : String) (g : Graph) (w : Pattern) :
    Except String (Vertex p mode root g w) := do
  match read : readState p mode root w with
  | .error msg => throw msg
  | .ok state =>
    match compiled : route p mode state with
    | .error msg => throw msg
    | .ok route =>
      if ok : state.wire root = w ∧
          g.next w = (route.exits.nodes.map (State.wire root)).toFinset ∧
          (∀ s ∈ route.exits.nodes, readState p mode root (s.wire root) = .ok s) then
        return ⟨state,read,ok.1,route,compiled,ok.2.1,ok.2.2⟩
      else throw s!"{repr w}: the physical menu or the saved continuation disagrees with the source"

structure CheckedFrames {p mode root packet input g} (c : Checked p mode root packet input g) where
  vertices : List (Σ w : Pattern, Vertex p mode root g w)
  covers : vertices.map Sigma.fst = g.states
  entry : readState p mode root g.start = .ok (.eval root input [])

def qualify {p mode root packet input g} (c : Checked p mode root packet input g) :
    Except String (CheckedFrames c) := do
  let vertices ← g.states.mapM fun w => do return ⟨w,← readVertex p mode root g w⟩
  if covers : vertices.map Sigma.fst = g.states then
    have entry : readState p mode root g.start = .ok (.eval root input []) := by
      rw [c.origin]
      exact readState_eval c.typed .halt
    return ⟨vertices,covers,entry⟩
  else throw "the decoded vertices changed the graph carrier"

def graphStep (g : Graph) (w v : Pattern) := v ∈ g.next w

private theorem Vertex.edges {p mode root g w} (vertex : Vertex p mode root g w) (v : Pattern) :
    graphStep g w v ↔ v ∈ vertex.route.exits.nodes.map (State.wire root) := by
  simp [graphStep,vertex.menu]

/-- The checked graph lifts each edge to the source controller. The
decoded endpoint retains the original load and the source path to it. -/
theorem CheckedFrames.controller_run {p mode root packet input g} {c : Checked p mode root packet input g}
    (checked : CheckedFrames c) {w : Pattern} (run : Relation.ReflTransGen (graphStep g) g.start w) :
    ∃ state, readState p mode root w = .ok state ∧
      Relation.ReflTransGen (controllerStep p mode) (.eval root input []) state := by
  induction run with
  | refl => exact ⟨_,checked.entry,.refl⟩
  | @tail a b _ move ih =>
    obtain ⟨state,read,earlier⟩ := ih
    have known := (c.closed (a,b) (Graph.mem_next.mp move)).1
    obtain ⟨⟨_,vertex⟩,_,rfl⟩ := List.mem_map.mp (checked.covers.symm ▸ known)
    have same := Except.ok.inj (vertex.read.symm.trans read)
    obtain ⟨next,seen,rfl⟩ := List.mem_map.mp ((vertex.edges b).mp move)
    exact ⟨next,vertex.shifted next seen,.tail (same.symm ▸ earlier) ⟨vertex.route,vertex.routed,seen⟩⟩

/-- Every checked native path decodes to a typed source state. The saved
frames retain returned values at visited ports, and a reached return carries
a value of the authored strategy. -/
theorem CheckedFrames.reachable_ready {p mode root packet input g} {c : Checked p mode root packet input g}
    (checked : CheckedFrames c) (source : LocalVisits p mode) (roots : RootsPreserve p) {w : Pattern}
    (run : Relation.ReflTransGen (graphStep g) g.start w) :
    ∃ state, readState p mode root w = .ok state ∧ TypedState p mode root state ∧ state.Ready p mode := by
  obtain ⟨state,read,steps⟩ := checked.controller_run run
  exact ⟨state,read,controller_readiness source roots c.typed steps⟩

theorem CheckedFrames.reachable {p mode root packet input g} {c : Checked p mode root packet input g}
    (checked : CheckedFrames c) (source : LocalVisits p mode) (roots : RootsPreserve p) {w : Pattern}
    (run : Relation.ReflTransGen (graphStep g) g.start w) :
    ∃ state, readState p mode root w = .ok state ∧ TypedState p mode root state := by
  obtain ⟨state,read,typed,_⟩ := checked.reachable_ready source roots run
  exact ⟨state,read,typed⟩

private theorem Vertex.target {p mode root g w} (vertex : Vertex p mode root g w) (goal : Goal) :
    Segment (graphStep g) (fun w => goal.hit root w = true) w true
      (vertex.route.exits.frontier goal (State.wire root)) := by
  have observed : goal.hit root w = vertex.route.exits.accepts goal :=
    (congrArg (goal.hit root) vertex.wire.symm).trans (vertex.route.observation root goal)
  cases exits : vertex.route.exits with
  | blocked =>
    apply Segment.deadlock
    · simp [observed,exits,Exits.accepts]
    · intro v move
      have read := (vertex.edges v).mp move
      simp [exits,Exits.nodes] at read
  | moves first more =>
    have live : ∃ v, v ∈ (first::more).map (State.wire root) :=
      ⟨first.wire root,List.mem_map_of_mem List.mem_cons_self⟩
    apply Segment.menu (by simp [observed,exits,Exits.accepts]) live
    simpa [exits,Exits.nodes] using vertex.edges
  | done_ v =>
    by_cases ok : goal.accepts v = true
    · rw [Exits.frontier,ite_eq_left ok]
      exact .success (by simp [observed,exits,Exits.accepts,ok])
    · rw [Exits.frontier,ite_eq_right ok]
      apply Segment.deadlock
      · simpa [observed,exits,Exits.accepts] using ok
      · intro u move
        have read := (vertex.edges u).mp move
        simp [exits,Exits.nodes] at read

def link (p : Program) (mode root : String) (g : Graph) (s : Source mode) (w : Pattern) :=
  w ∈ g.states ∧ ∃ state, readState p mode root w = .ok state ∧ s = state.source p mode

def rank (p : Program) (mode root : String) (w : Pattern) :=
  match readState p mode root w with | .ok s => s.rank | .error _ => 0

private theorem checked_matching {p mode root packet input g} (c : Checked p mode root packet input g)
    {w : Pattern} (vertex : Vertex p mode root g w) (goal : Goal) :
    Matching (link p mode root g) (rank p mode root) w vertex.route.paid
      (vertex.route.exits.frontier goal (State.source p mode))
      (vertex.route.exits.frontier goal (State.wire root)) := by
  have here : rank p mode root w = vertex.state.rank := by simp [rank,vertex.read]
  have next (s : State) (mem : s ∈ vertex.route.exits.nodes) :
      link p mode root g (s.source p mode) (s.wire root) := by
    have move := (vertex.edges _).mpr (List.mem_map_of_mem mem)
    have h := (c.closed _ (Graph.mem_next.mp move)).2
    exact ⟨h,s,vertex.shifted s mem,rfl⟩
  cases exits : vertex.route.exits with
  | blocked => exact .blocked
  | done_ v =>
    by_cases yes : goal.accepts v = true
    · simp only [Exits.frontier,yes]
      exact .open_ (by simp) (by simp) (by simp)
    · simp only [Exits.frontier,yes]
      exact .blocked
  | moves first more =>
    apply Matching.open_
    · intro s leaf
      obtain ⟨t,mem,rfl⟩ := List.mem_map.mp leaf
      exact ⟨t.wire root,List.mem_map_of_mem mem,next t (by simpa [exits,Exits.nodes] using mem)⟩
    · intro wire leaf
      obtain ⟨t,mem,rfl⟩ := List.mem_map.mp leaf
      exact ⟨t.source p mode,List.mem_map_of_mem mem,next t (by simpa [exits,Exits.nodes] using mem)⟩
    · intro idle wire leaf
      obtain ⟨t,mem,rfl⟩ := List.mem_map.mp leaf
      have inside : t ∈ vertex.route.exits.nodes := by simpa [exits,Exits.nodes] using mem
      simpa [rank,vertex.read,vertex.shifted t inside] using vertex.route.rank idle t inside

theorem CheckedFrames.agreement {p mode root packet input g} {c : Checked p mode root packet input g}
    (checked : CheckedFrames c) (goal : Goal) :
    SegmentAgreement (sourceStep p mode) (graphStep g) (sourceGoal goal) (fun w => goal.hit root w = true)
      (link p mode root g) (rank p mode root) := by
  rintro source wire ⟨mem,state,read,rfl⟩
  obtain ⟨⟨w,vertex⟩,seen,rfl⟩ := List.mem_map.mp (checked.covers.symm ▸ mem)
  have same : vertex.state = state := Except.ok.inj (vertex.read.symm.trans read)
  rw [←same]
  exact ⟨vertex.route.paid,_,_,vertex.route.source goal,vertex.target goal,checked_matching c vertex goal⟩

theorem CheckedFrames.authored_must {p mode root packet input g} {c : Checked p mode root packet input g}
    (checked : CheckedFrames c) (goal : Goal) :
    c.result goal = .yes ↔ Inevitable (sourceStep p mode) (sourceGoal goal) (Configuration.load input) := by
  rw [c.graph_exact]
  exact segmented_iff (checked.agreement goal)
    (show link p mode root g (Configuration.load input) g.start from
      ⟨c.starts,State.eval root input [],checked.entry,rfl⟩)

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames

end
