module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedReference
public import Mettapedia.GSLT.Control.EvaluationMust
import all Mettapedia.GSLT.Control.EvaluationMust
import all Mettapedia.GSLT.Compilation.EvaluationClosedPremiseWire

/-! # Checking a complete emitted CEK graph

The native observer provides reached states, move requests, replies and
edges. A checker recomputes each complete reference menu, including private
negative queries, and checks that every successor is covered. This
licenses both universal answers and an avoiding terminal or cycle.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open EvaluationMachineLowering
open EvaluationStructuralValues
open Mettapedia.GSLT.InevitableObservation
open Control.AuthoredEvaluation.Must (Result inspect inspect_exact inspect_pending carry)
open private mem_cut from Mettapedia.GSLT.Control.EvaluationMust
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (readTerm)

inductive Goal where
  | anyValue
  | exactValue (term : Pattern)
  deriving DecidableEq

def Goal.hit (goal : Goal) (sort : String) : Pattern → Bool
  | .apply h [v] => h == NativeTable.layout.done_ sort && match goal with
    | .anyValue => true
    | .exactValue t => v == t
  | _ => false

def place (stateSort : String) : Atom → Except String Pattern
  | .expression [.symbol "at",.symbol "nil",.expression [.symbol "tc",.grounded (.string sort)],t] =>
    if sort = stateSort then readTerm t else throw s!"expected state sort {stateSort}, saw {sort}"
  | _ => throw "expected a top-level physical machine state"

structure Graph where
  start : Pattern
  states : List Pattern
  edges : Finset (Pattern × Pattern)
  asked : Finset Pattern
  answered : Finset (Pattern × Pattern)

def readGraph (rows : List Atom) (stateSort : String) : Except String Graph := do
  let mut origins := []
  let mut states := []
  let mut edges := []
  let mut asked := []
  let mut answered := []
  for row in rows do
    match row with
    | .expression [.symbol "origin",s] => origins := (← place stateSort s) :: origins
    | .expression [.symbol "seen",s] => states := (← place stateSort s) :: states
    | .expression [.symbol "edge",s,t] => edges := (← place stateSort s,← place stateSort t) :: edges
    | .expression [.symbol "demand",.symbol "move",s] => asked := (← place stateSort s) :: asked
    | .expression [.symbol "answer",.symbol "move",s,t] => answered := (← place stateSort s,← place stateSort t) :: answered
    | .expression (.symbol "origin" :: _) | .expression (.symbol "seen" :: _) | .expression (.symbol "edge" :: _) => throw "a malformed physical graph record"
    | .expression (.symbol "demand" :: .symbol "move" :: _) | .expression (.symbol "answer" :: .symbol "move" :: _) => throw "a malformed physical move record"
    | _ => pure ()
  let [start] := origins | throw "expected one origin"
  return ⟨start,states.reverse.eraseDups,edges.toFinset,asked.toFinset,answered.toFinset⟩

def Graph.next (g : Graph) (s : Pattern) := (g.edges.filter (fun pair => pair.1 = s)).image Prod.snd

theorem Graph.mem_next {g : Graph} {s t : Pattern} : t ∈ g.next s ↔ (s,t) ∈ g.edges := by
  simp only [Graph.next,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨x,y⟩,⟨seen,rfl⟩,rfl⟩; exact seen
  · intro found; exact ⟨(s,t),⟨found,rfl⟩,rfl⟩

structure Checked (p : EvaluationLocalWords.Program) (mode sort : String) (packet : Wire.Packet) (input : Pattern) (g : Graph) where
  installed : Installation.Installed p mode packet
  admitted_ : admitted (Installation.combined p.presentation packet) = true
  typed : ConstructorEquality.Object (ConstructorEquality.Wire.signature p.presentation) sort input
  origin : g.start = load NativeTable.layout sort input
  starts : g.start ∈ g.states
  asked : g.asked = g.states.toFinset
  replies : g.answered = g.edges
  closed : ∀ e ∈ g.edges, e.1 ∈ g.states ∧ e.2 ∈ g.states
  menu_ : ∀ s ∈ g.states, g.next s = successors p packet installed.service.links s

def check (p : EvaluationLocalWords.Program) (mode sort : String) (packet : Wire.Packet)
    (installed : Installation.Installed p mode packet) (input : Pattern) (g : Graph) :
    Except String (Checked p mode sort packet input g) := do
  let code := Installation.combined p.presentation packet
  if valid : admitted code = true then
    if typed : ConstructorEquality.objectAt (ConstructorEquality.Wire.signature p.presentation) sort input = true then
      if origin : g.start = load NativeTable.layout sort input ∧ g.start ∈ g.states then
        if inventories : g.asked = g.states.toFinset ∧ g.answered = g.edges then
          if closed : ∀ e ∈ g.edges, e.1 ∈ g.states ∧ e.2 ∈ g.states then
            if menus : ∀ s ∈ g.states, g.next s = successors p packet installed.service.links s then
              return ⟨installed,valid,(ConstructorEquality.objectAt_iff ..).mp typed,origin.1,origin.2,
                inventories.1,inventories.2,closed,menus⟩
            else throw "an emitted successor menu differs from its guarded reference menu"
          else throw "a graph edge leaves the declared carrier"
        else throw "seen states, move requests, replies and edges do not agree"
      else throw "the graph origin is not the selected load"
    else throw "the input is not a closed constructor term at the requested sort"
  else throw "a machine rule lacks a finite bound on its reference menu"

abbrev Checked.step {p mode sort packet input g} (c : Checked p mode sort packet input g) :=
  Step (provider p.presentation c.installed.service.links) (Installation.combined p.presentation packet)

theorem Checked.edge_iff {p mode sort packet input g} (c : Checked p mode sort packet input g)
    {s t : Pattern} (inside : s ∈ g.states) : (s,t) ∈ g.edges ↔ c.step s t := by
  rw [← Graph.mem_next,c.menu_ s inside]
  exact successors_exact c.installed c.admitted_ s t

def Checked.result {p mode sort packet input g} (c : Checked p mode sort packet input g) (goal : Goal) : Result Pattern :=
  inspect g.next (goal.hit sort) g.states.toFinset ⟨g.start,List.mem_toFinset.mpr c.starts⟩

theorem Checked.result_total {p mode sort packet input g} (c : Checked p mode sort packet input g) (goal : Goal) :
    c.result goal ≠ .pending := by
  intro pending
  have open_ := (inspect_pending ..).mp pending
  apply open_
  intro x _ y step
  exact List.mem_toFinset.mpr (c.closed (x,y) (Graph.mem_next.mp (mem_cut.mp step).2)).2

theorem Checked.graph_exact {p mode sort packet input g} (c : Checked p mode sort packet input g) (goal : Goal) :
    c.result goal = .yes ↔ Inevitable (fun a b => b ∈ g.next a) (fun s => goal.hit sort s = true) g.start := by
  have closed : ∀ x ∈ g.states.toFinset, Control.AuthoredEvaluation.Must.cut g.next (goal.hit sort) x ⊆ g.states.toFinset := by
    intro x _ y step
    exact List.mem_toFinset.mpr (c.closed (x,y) (Graph.mem_next.mp (mem_cut.mp step).2)).2
  exact inspect_exact _ _ _ _ closed

theorem Checked.result_exact {p mode sort packet input g} (c : Checked p mode sort packet input g) (goal : Goal) :
    c.result goal = .yes ↔ Inevitable c.step (fun s => goal.hit sort s = true) (load NativeTable.layout sort input) := by
  rw [c.graph_exact,← c.origin]
  let rel (x y : Pattern) := x = y ∧ x ∈ g.states
  let a (x y : Pattern) := y ∈ g.next x
  have forth : ∀ x y, rel x y → ∀ u, a x u → ∃ v, c.step y v ∧ rel u v := by
    rintro x _ ⟨rfl,mem⟩ u moved
    have e := Graph.mem_next.mp moved
    exact ⟨u,(c.edge_iff mem).mp e,rfl,(c.closed _ e).2⟩
  have back : ∀ x y, rel x y → ∀ v, c.step y v → ∃ u, a x u ∧ rel u v := by
    rintro x _ ⟨rfl,mem⟩ v moved
    have e := (c.edge_iff mem).mpr moved
    exact ⟨v,Graph.mem_next.mpr e,rfl,(c.closed _ e).2⟩
  constructor
  · intro win
    exact carry (rel := rel) (fun _ _ h => h.1 ▸ id) forth back win _ ⟨rfl,c.starts⟩
  · intro win
    exact carry (rel := fun y x => rel x y) (fun _ _ h => h.1.symm ▸ id)
      (fun x y h v moved => back y x h v moved) (fun x y h v moved => forth y x h v moved) win _ ⟨rfl,c.starts⟩

/-- Follow the given physical edges. Each step must leave a state where
the goal has yet to hold. The result is the last state in the path. -/
def Graph.follow (g : Graph) (hit : Pattern → Bool) : Pattern → List Pattern → Option Pattern
  | start,[] => some start
  | start,y :: ys => if !hit start && decide ((start,y) ∈ g.edges) then g.follow hit y ys else none

private theorem Checked.follow_sound {p mode sort packet input g} (c : Checked p mode sort packet input g)
    (goal : Goal) {start : Pattern} (seen : start ∈ g.states) {path : List Pattern} {last : Pattern}
    (valid : g.follow (goal.hit sort) start path = some last) :
    Relation.ReflTransGen (before c.step (fun s => goal.hit sort s = true)) start last ∧ last ∈ g.states := by
  induction path generalizing start with
  | nil =>
    cases valid
    exact ⟨.refl,seen⟩
  | cons y ys ih =>
    unfold Graph.follow at valid
    split at valid
    next passed =>
      have ⟨avoid,edge⟩ := Bool.and_eq_true_iff.mp passed
      have move : (start,y) ∈ g.edges := of_decide_eq_true edge
      obtain ⟨tail,arrives⟩ := ih (c.closed _ move).2 valid
      exact ⟨tail.head ⟨by simpa using avoid,
        (c.edge_iff seen).mp move⟩,arrives⟩
    next => contradiction

theorem Checked.terminal_replay {p mode sort packet input g} (c : Checked p mode sort packet input g)
    (goal : Goal) {path : List Pattern} {z : Pattern} (valid : g.follow (goal.hit sort) g.start path = some z)
    (miss : goal.hit sort z = false) (terminal : g.next z = ∅) :
    ¬ Inevitable c.step (fun s => goal.hit sort s = true) (load NativeTable.layout sort input) := by
  obtain ⟨route,within⟩ := c.follow_sound goal c.starts valid
  rw [← c.origin,maximal_runs_iff]
  intro every
  refine every.2 ⟨z,route,by simp [miss],?_⟩
  rintro ⟨t,moved⟩
  have found := Graph.mem_next.mpr ((c.edge_iff within).mpr moved)
  simp [terminal] at found

private theorem no_self {r : Pattern → Pattern → Prop} {x : Pattern} (good : Acc r x) : ¬ r x x := by
  induction good with
  | intro y _ ih => exact fun loop => ih y loop loop

private theorem inevitable_along {step : Pattern → Pattern → Prop} {hit : Pattern → Prop} {s t : Pattern}
    (path : Relation.ReflTransGen (before step hit) s t) (wins : Inevitable step hit s) :
    Inevitable step hit t := by
  induction path with
  | refl => exact wins
  | tail _ moved ih => exact Mettapedia.GSLT.InevitableObservation.next ih moved

theorem Checked.cycle_replay {p mode sort packet input g} (c : Checked p mode sort packet input g)
    (goal : Goal) {stem tail : List Pattern} {pivot after_ : Pattern}
    (reach : g.follow (goal.hit sort) g.start stem = some pivot)
    (loop : g.follow (goal.hit sort) pivot (after_ :: tail) = some pivot) :
    ¬ Inevitable c.step (fun s => goal.hit sort s = true) (load NativeTable.layout sort input) := by
  let hit := fun s => goal.hit sort s = true
  obtain ⟨route,within⟩ := c.follow_sound goal c.starts reach
  unfold Graph.follow at loop
  split at loop
  next passed =>
    have ⟨avoid,edge⟩ := Bool.and_eq_true_iff.mp passed
    have move : (pivot,after_) ∈ g.edges := of_decide_eq_true edge
    have first : before c.step hit pivot after_ := ⟨by simpa [hit] using avoid,(c.edge_iff within).mp move⟩
    obtain ⟨back,_⟩ := c.follow_sound goal (c.closed _ move).2 loop
    intro every
    have atPivot := inevitable_along route (c.origin.symm ▸ every)
    have access := ((characterization ..).mp atPivot).1
    have cycle : Relation.TransGen (before c.step hit) pivot pivot := Relation.TransGen.head' first back
    exact no_self access.transGen ((Relation.transGen_swap).mpr cycle)
  next => contradiction

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference
