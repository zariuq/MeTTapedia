module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.IndependentScheduling

/-!
# Finishing independent domains in a prescribed order

At each step retain every transition at the first enabled key. This
restriction removes interleavings. It preserves all final states of the
independent product, even with divergent and locally competing branches.
The proof constructs a serial path to each requested tuple of results.
A finite list need only cover the initially active keys.

This differs from allowing parallel waves as extra steps. An ordered
run cannot in general reproduce an intermediate state of the product.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.SerialOrder

open _root_.Relation
open Mettapedia.Logic.Relation
open StrategyNeed (results)
open KeyedInterleaving (Step Local fibre update)

universe u v w
variable {Key : Type u} {X : Type v} {Y : Type w}

/-- Interleaving, with no restriction on the chosen key. -/
def anyKey (fire : Key → X → X → Prop) (s t : X) : Prop := ∃ i, fire i s t

/-- All alternatives at the first enabled key remain available. -/
def priority (fire : Key → X → X → Prop) : List Key → X → X → Prop
  | [], _, _ => False
  | i :: rest, s, t => fire i s t ∨ (IsNormal (fire i) s ∧ priority fire rest s t)

variable {fire : Key → X → X → Prop} {order : List Key} {s t : X}

theorem selected (edge : priority fire order s t) : ∃ i ∈ order, fire i s t := by
  induction order with
  | nil => contradiction
  | cons i rest ih =>
    rcases edge with first | ⟨_,later⟩
    · exact ⟨i,List.mem_cons_self,first⟩
    obtain ⟨j,mem,step⟩ := ih later
    exact ⟨j,List.mem_cons_of_mem _ mem,step⟩

theorem priority_normal :
    IsNormal (priority fire order) s ↔ ∀ i ∈ order, IsNormal (fire i) s := by
  induction order with
  | nil => simp [IsNormal, priority]
  | cons i rest ih =>
    constructor
    · intro halt
      have first : IsNormal (fire i) s := fun t h => halt t (.inl h)
      have next : IsNormal (priority fire rest) s := fun t h => halt t (.inr ⟨first,h⟩)
      intro j mem
      rcases List.mem_cons.mp mem with rfl | inRest
      · exact first
      · exact ih.mp next j inRest
    · intro all t edge
      obtain ⟨j,mem,step⟩ := selected edge
      exact all j mem t step

/-- A representation with one lifting and projection law per key also
transports the test that all preceding keys are disabled. -/
theorem priority_bisimulation {other : Key → Y → Y → Prop} {project : X → Y}
    (laws : ∀ i, FunctionalBisimulation (fire i) (other i) project) (keys : List Key) :
    FunctionalBisimulation (priority fire keys) (priority other keys) project := by
  induction keys with
  | nil => exact ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩
  | cons i rest ih =>
    constructor
    · rintro a b (edge | ⟨disabled,later⟩)
      · exact .inl ((laws i).map edge)
      · exact .inr ⟨(laws i).normal_iff.mpr disabled, ih.map later⟩
    · rintro a b (edge | ⟨disabled,later⟩)
      · obtain ⟨t,h,rfl⟩ := (laws i).lift edge
        exact ⟨t,.inl h,rfl⟩
      · obtain ⟨t,h,rfl⟩ := ih.lift later
        exact ⟨t,.inr ⟨(laws i).normal_iff.mp disabled,h⟩,rfl⟩

theorem any_bisimulation {other : Key → Y → Y → Prop} {project : X → Y}
    (laws : ∀ i, FunctionalBisimulation (fire i) (other i) project) :
    FunctionalBisimulation (anyKey fire) (anyKey other) project where
  map := fun _ _ ⟨i,h⟩ => ⟨i,(laws i).map h⟩
  lift := by
    rintro a _ ⟨i,h⟩
    obtain ⟨t,step,rfl⟩ := (laws i).lift h
    exact ⟨t,⟨i,step⟩,rfl⟩

section Product

variable {Cell : Key → Type v} {move : ∀ i, Cell i → Cell i → Prop}
    {start finish : ∀ i, Cell i}

/-- A transition at one location leaves every other location unchanged. -/
def atKey (move : ∀ i, Cell i → Cell i → Prop) (i : Key) (x y : ∀ i, Cell i) : Prop :=
  move i (x i) (y i) ∧ ∀ j, j ≠ i → y j = x j

abbrev serial (move : ∀ i, Cell i → Cell i → Prop) := priority (atKey move)

theorem atKey_normal {i : Key} :
    IsNormal (atKey move i) start ↔ IsNormal (move i) (start i) := by
  classical
  constructor
  · intro halt y action
    exact halt (Function.update start i y) ⟨by simpa,fun j ne => Function.update_of_ne ne ..⟩
  · exact fun halt _ step => halt _ step.1

theorem serial_normal :
    IsNormal (serial move order) start ↔ ∀ i ∈ order, IsNormal (move i) (start i) := by
  simp only [serial,priority_normal,atKey_normal]

theorem forget (path : ReflTransGen (serial move order) start finish) :
    ReflTransGen (Step move) start finish := by
  refine ReflTransGen.mono (fun x y edge => ?_) _ _ path
  obtain ⟨i,_,h⟩ := selected edge
  exact ⟨i,h⟩

theorem unchanged (path : ReflTransGen (serial move order) start finish)
    {i : Key} (outside : i ∉ order) : finish i = start i := by
  induction path with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨j,mem,_,frame⟩ := selected edge
    exact (frame i (fun eq => outside (eq ▸ mem))).trans ih

private theorem first_path [DecidableEq Key] (i : Key) (rest : List Key)
    {z : Cell i} (path : ReflTransGen (move i) (start i) z) :
    ReflTransGen (serial move (i :: rest)) start (Function.update start i z) := by
  have lift : ∀ x y, move i x y → serial move (i :: rest)
      (Function.update start i x) (Function.update start i y) := by
    intro x y h
    exact .inl ⟨by simpa,fun j ne => by simp [Function.update_of_ne ne]⟩
  simpa only [Function.onFun,Function.update_eq_self] using
    ReflTransGen.lift (p := serial move (i :: rest)) (Function.update start i) lift _ _ path

private theorem after_first {i : Key} (idle : IsNormal (move i) (start i))
    (path : ReflTransGen (serial move order) start finish) :
    ReflTransGen (serial move (i :: order)) start finish := by
  induction path with
  | refl => exact .refl
  | tail earlier edge ih =>
    have same := idle.reflTransGen_eq ((KeyedInterleaving.reachable_iff.mp (forget earlier)).2 i)
    exact ih.tail (.inr ⟨atKey_normal.mpr (same.symm ▸ idle),edge⟩)

/-- Construct a permitted path to each independently chosen tuple of
local outcomes. A later repeat of a key is already terminal. -/
theorem serialize (each : ∀ i ∈ order, finish i ∈ results (move i) (start i))
    (frame : ∀ i ∉ order, finish i = start i) :
    ReflTransGen (serial move order) start finish := by
  classical
  induction order generalizing start with
  | nil =>
    have eq : finish = start := funext fun i => frame i (by simp)
    rw [eq]
  | cons i rest ih =>
    let middle := Function.update start i (finish i)
    have first := each i List.mem_cons_self
    have same : middle i = finish i := Function.update_self ..
    have stopped : IsNormal (move i) (middle i) := by rw [same]; exact first.2
    refine (first_path i rest first.1).trans (after_first stopped (ih (start := middle) ?_ ?_))
    · intro j member
      by_cases eq : j = i
      · subst j
        rw [same]
        exact ⟨.refl,first.2⟩
      · rw [show middle j = start j from Function.update_of_ne eq ..]
        exact each j (List.mem_cons_of_mem _ member)
    · intro j outside
      by_cases eq : j = i
      · subst j
        exact same.symm
      · exact (frame j (by simp [eq,outside])).trans (Function.update_of_ne eq ..).symm

theorem serial_iff :
    finish ∈ results (serial move order) start ↔
      (∀ i ∈ order, finish i ∈ results (move i) (start i)) ∧ ∀ i ∉ order, finish i = start i := by
  constructor
  · rintro ⟨path,halt⟩
    exact ⟨fun i mem => ⟨(KeyedInterleaving.reachable_iff.mp (forget path)).2 i,
      serial_normal.mp halt i mem⟩,fun _ h => unchanged path h⟩
  · rintro ⟨each,frame⟩
    exact ⟨serialize each frame,serial_normal.mpr fun i h => (each i h).2⟩

/-- Coverage of *initially active* locations suffices. No local
termination, determinism, finite branching or confluence is required. -/
theorem results_eq (covers : ∀ i ∉ order, IsNormal (move i) (start i)) :
    results (serial move order) start = results (Step move) start := by
  classical
  ext finish
  rw [serial_iff,KeyedInterleaving.outcome_iff]
  constructor
  · rintro ⟨each,frame⟩
    refine ⟨⟨order.toFinset,by simpa using covers⟩,fun i => ?_⟩
    by_cases inside : i ∈ order
    · exact each i inside
    · rw [frame i inside]
      exact ⟨.refl,covers i inside⟩
  · rintro ⟨_,each⟩
    exact ⟨fun i _ => each i,fun i h => (covers i h).reflTransGen_eq (each i).1⟩

theorem serial_results (covers : ∀ i, i ∈ order) :
    results (serial move order) start = results (Step move) start :=
  results_eq fun i h => False.elim (h (covers i))

theorem serial_factorization (covers : ∀ i, i ∈ order) :
    finish ∈ results (serial move order) start ↔ ∀ i, finish i ∈ results (move i) (start i) := by
  rw [serial_iff]
  exact ⟨fun h i => h.1 i (covers i), fun h => ⟨fun i _ => h i,fun i hn => (hn (covers i)).elim⟩⟩

theorem serial_halted (covers : ∀ i, i ∈ order) :
    IsNormal (serial move order) start ↔ IsNormal (Step move) start := by
  rw [serial_normal,KeyedInterleaving.normal_iff]
  exact ⟨fun h i => h i (covers i),fun h i _ => h i⟩

variable {proposal : ∀ i, (∀ j, Cell j) → Cell i → Prop}

/-- At the original proposal interface, prioritize by actual enabledness
in the current store. No projection is used to choose a domain. -/
def propose (proposal : ∀ i, (∀ j, Cell j) → Cell i → Prop)
    (i : Key) (x y : ∀ i, Cell i) : Prop :=
  proposal i x (y i) ∧ ∀ j, j ≠ i → y j = x j

theorem propose_eq (locality : Local proposal) :
    propose proposal = atKey (fibre proposal) := by
  funext i x y
  apply propext
  exact and_congr ⟨fun h => ⟨x,rfl,h⟩,fun ⟨_,same,h⟩ => locality same h⟩ Iff.rfl

theorem local_results (covers : ∀ i, i ∈ order) (locality : Local proposal) :
    results (priority (propose proposal) order) start = results (update proposal) start := by
  rw [propose_eq locality,KeyedInterleaving.update_eq locality]
  exact serial_results covers

/-- A terminal test is still interpreted on the complete original structure. -/
theorem observations (bank : NativeStructure (∀ i, Cell i)) (semantics : moves bank = update proposal)
    (covers : ∀ i, i ∈ order) (locality : Local proposal) (start : ∀ i, Cell i) (test : Formula 0) :
    let finals := results (priority (propose proposal) order) start
    (bank.sat Env.closed (mayFinish test) start ↔ ∃ last ∈ finals, bank.sat Env.closed test last) ∧
    (bank.sat Env.closed (allResults test) start ↔ ∀ last ∈ finals, bank.sat Env.closed test last) := by
  simp only [mayFinish_iff,allResults_iff,semantics,local_results covers locality,and_self]

end Product
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.SerialOrder
