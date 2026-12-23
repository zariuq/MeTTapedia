module

public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionComponents

/-!
# Joining typed endpoints and hypotheses at one vertex

A placement records the image of each slot in the common context.
The ordinal of a hypothesis is independent of the slot numbers used
by its own terms. The construction keeps equal hypotheses as separate
occurrences, in source order.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.TypedDiagram

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Receiving (Plan Hop positive)
open IndCompiler.Contextual DependentJudgments
open LbnfDecode (Decode)
open SortReadback (bind_ok)

open QuestionContexts (Frame Placement)
variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan)

structure Positioned (frame : Frame) where
  arrival : D.Arrival
  place : Placement arrival.frame frame

namespace Positioned

variable {D : TypedDiagram r lookup plan} {s t : Frame} (x : D.Positioned s)

def later (p : Placement s t) : D.Positioned t :=
  ⟨x.arrival,x.place.compose p⟩

abbrev source := x.arrival.source

def goal : Motion.Goal D.receiver.program.root.judgments s.size :=
  x.arrival.image.val.goal.atSub (renSub x.place.map)

theorem typed (formed : FormationSensitive.ContextFormation (rules D.receiver.program.root.entry)
    s.context) : Valid D.receiver.program.root.entry (x.goal.requirements s.context) := by
  obtain ⟨_,checked⟩ := List.forall_mem_append.mp x.arrival.image.property
  exact Motion.Goal.specialize checked formed (x.place.valid _)

theorem actual (p : Placement s t) :
    (x.later p).goal =
      ((x.arrival.visit.via.action.val.goal x.arrival.original.val.goal).atSub
        (renSub x.place.map)).atSub (renSub p.map) := by
  exact (Motion.Goal.specialize_twice x.arrival.image.val.goal (renSub x.place.map)
    (renSub p.map)).symm

theorem origin :
    ∃ w i lead word, vertex x.source.site = .ok x.arrival.visit.start ∧
      plan.origins.find? (fun row => row.1 == x.arrival.visit.start) = some (w,i,lead) ∧
      (w == x.arrival.visit.start) = true ∧ x.arrival.visit.hops = lead ++ word ∧
      List.Forall₂ (fun j link => plan.maps[j]? = some link) (plan.square.route i) word :=
  D.selected_route x.arrival.route

theorem aligned (i j : Fin x.arrival.frame.size)
    (diff : x.arrival.frame.names i ≠ x.arrival.frame.names j) :
    x.place.map i ≠ x.place.map j := x.place.distinct _ _ diff

end Positioned

structure Assembly where
  frame : Frame
  parts : List (D.Positioned frame)

namespace Assembly

variable {D : TypedDiagram r lookup plan}

def extend (a : D.Arrival) (tail : D.Assembly) : Decode D.Assembly := do
  let common ← QuestionContexts.join tail.frame a.frame
  return ⟨common.frame,⟨a,common.right⟩ :: tail.parts.map (fun x => x.later common.left)⟩

def collect : List D.Arrival → Decode D.Assembly
  | [] => .ok ⟨.empty,[]⟩
  | a :: xs => do extend a (← collect xs)

theorem order {xs : List D.Arrival} {b : D.Assembly} (ok : collect xs = .ok b) :
    b.parts.map (fun x => x.arrival) = xs := by
  induction xs generalizing b with
  | nil => cases ok; rfl
  | cons a xs ih =>
    obtain ⟨tail,seen,added⟩ := bind_ok ok
    obtain ⟨j,_,last⟩ := bind_ok added
    cases Except.ok.inj last
    simp only [List.map_cons,List.map_map,Function.comp_def,Positioned.later,ih seen]

def gather (D : TypedDiagram r lookup plan) (ps : List Part) : Decode D.Assembly := do
  collect (← ps.mapM D.arrive)

theorem sources {ps : List Part} {b : D.Assembly} (ok : gather D ps = .ok b) :
    b.parts.map (fun x => x.source) = ps := by
  obtain ⟨items,read,done⟩ := bind_ok ok
  have paired := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read
  have fromInput : items.map (fun a => a.source) = ps := by
    clear done ok read
    induction paired with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons,D.arrives h,ih]
  rw [← fromInput,← order done,List.map_map]
  rfl

/-- Rigid objects can occur in just one member of a sequent. Every
explicit caller must list the same slots. -/
def callerNames (x : D.Arrival) :=
  x.tags.filterMap fun tag => match tag with
    | .rigid _ => none
    | .caller name => some name

def asCall {s : Frame} (x : D.Positioned s) : Decode (Call D.receiver.program.root.judgments s.size) := do
  let .judgment c := x.goal | throw "expected a judgment at this position"
  return c

def judgment (b : D.Assembly) : Decode (Motion.Query D.receiver.program.root) := do
  let goal :: facts := b.parts | throw "missing conclusion"
  unless facts.all (fun fact => decide (callerNames fact.arrival = callerNames goal.arrival)) do
    throw "the local contexts of the received hypotheses do not agree"
  return ⟨_,b.frame.context,← facts.mapM asCall,.judgment (← asCall goal)⟩

def path (b : D.Assembly) : Decode (Motion.Query D.receiver.program.root) := do
  let [x,y] := b.parts | throw "expected two endpoints"
  let .path l _ := x.goal | throw "expected a starting point"
  let .path _ r := y.goal | throw "expected an ending point"
  return ⟨_,b.frame.context,[],.path l r⟩

theorem judgment_order {b : D.Assembly} {v : Motion.Query D.receiver.program.root}
    (seen : judgment b = .ok v) : ∃ goal facts hs c, b.parts = goal :: facts ∧
      List.Forall₂ (fun x y => asCall x = .ok y) facts hs ∧ asCall goal = .ok c ∧
      v = ⟨_,b.frame.context,hs,.judgment c⟩ := by
  unfold judgment at seen
  split at seen <;> try contradiction
  split at seen <;> try contradiction
  obtain ⟨hs,each,seen⟩ := bind_ok seen
  obtain ⟨c,last,seen⟩ := bind_ok seen
  cases Except.ok.inj seen
  exact ⟨_,_,_,_,by assumption,Mettapedia.Data.List.mapM_success_forall₂ _ _ _ each,last,rfl⟩

theorem endpoints {b : D.Assembly} {v : Motion.Query D.receiver.program.root}
    (seen : path b = .ok v) : ∃ x y l r u w, b.parts = [x,y] ∧
      x.goal = .path l u ∧ y.goal = .path w r ∧ v = ⟨_,b.frame.context,[],.path l r⟩ := by
  unfold path at seen
  repeat' first | contradiction | split at seen
  cases Except.ok.inj seen
  exact ⟨_,_,_,_,_,_,by assumption,by assumption,by assumption,rfl⟩

end Assembly

#print axioms Assembly.sources
#print axioms Assembly.judgment_order
#print axioms Assembly.endpoints

end Mettapedia.GSLT.FamilyInterpretation.TypedDiagram
