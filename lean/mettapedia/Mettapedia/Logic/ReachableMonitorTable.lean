module

public import Mettapedia.Logic.Relation.BoundedReachability
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Set.Finite.Basic

/-! # Numbering the reachable states of a finite-alphabet monitor

A bounded exploration starts from one memory and enumerates its successors.
When the discovered list contains the initial memory and is closed under
every letter, its indices give a transition matrix for all finite words.
The ambient memory needs only decidable equality.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.ReachableMonitorTable

variable {R : Type*} {n : Nat} (δ : R → Fin n → R) (start : R)

/-- A finite word witnesses reachability from the initial memory, including
the empty word. -/
def Reachable (r : R) : Prop := ∃ w : List (Fin n), w.foldl δ start = r

def next (r : R) : List R := (List.finRange n).map (δ r)

theorem mem_next (q r : R) : q ∈ next δ r ↔ ∃ a, δ r a = q := by simp [next]

/-- The rows are materialized on installation, so running a word uses
only index lookups in the matrix. Every listed memory has a word witness. -/
structure Table where
  states : List R
  unique : states.Nodup
  initial : Fin states.length
  rows : Vector (Vector (Fin states.length) n) states.length
  initial_correct : states[initial] = start
  rows_correct : ∀ (i : Fin states.length) (a : Fin n), states[rows[i.val][a.val]] = δ states[i] a
  generated : ∀ r ∈ states, Reachable δ start r

namespace Table
variable {δ start} (t : Table δ start)
abbrev read (i : Fin t.states.length) := t.states[i]
def delta (i : Fin t.states.length) (a : Fin n) := t.rows[i.val][a.val]

theorem read_initial : t.read t.initial = start := t.initial_correct
theorem read_delta (i : Fin t.states.length) (a : Fin n) : t.read (t.delta i a) = δ (t.read i) a :=
  t.rows_correct i a

theorem read_foldl (i : Fin t.states.length) (word : List (Fin n)) :
    t.read (word.foldl t.delta i) = word.foldl δ (t.read i) := by
  induction word generalizing i with
  | nil => rfl
  | cons a w ih => simp only [List.foldl_cons,ih,t.read_delta]

theorem read_run (word : List (Fin n)) : t.read (word.foldl t.delta t.initial) = word.foldl δ start := by
  rw [t.read_foldl,t.read_initial]

theorem mem_iff (r : R) : r ∈ t.states ↔ Reachable δ start r := by
  refine ⟨t.generated r,?_⟩
  rintro ⟨word,rfl⟩
  rw [← t.read_run word]
  exact List.getElem_mem _

end Table

variable [DecidableEq R]

def candidates (fuel : Nat) := Relation.saturateNames (next δ) fuel [start]

theorem initial_mem (fuel : Nat) : start ∈ candidates δ start fuel := by
  rw [← List.mem_toFinset, candidates,Relation.saturateNames_refines _ _ _ (by simp)]
  exact Relation.subset_saturate _ _ (by simp)

private theorem saturated_reachable (fuel : Nat) (seeds : List R)
    (reachable : ∀ r ∈ seeds, Reachable δ start r) : ∀ r ∈ Relation.saturateNames (next δ) fuel seeds, Reachable δ start r := by
  induction fuel generalizing seeds with
  | zero => exact reachable
  | succ rounds ih =>
    rw [Relation.saturateNames]
    split
    · exact reachable
    · apply ih
      intro r h
      simp only [Relation.stepNames,List.mem_dedup,List.mem_append,List.mem_flatMap] at h
      rcases h with was | ⟨q,inside,edge⟩
      · exact reachable _ was
      · obtain ⟨a,rfl⟩ := (mem_next δ _ _).mp edge
        obtain ⟨word,rfl⟩ := reachable _ inside
        exact ⟨word ++ [a],by simp⟩

theorem candidates_reachable (fuel : Nat) (r : R) (listed : r ∈ candidates δ start fuel) : Reachable δ start r :=
  saturated_reachable δ start fuel [start] (by rintro m hm; obtain rfl := List.mem_singleton.mp hm; exact ⟨[],rfl⟩) r listed

def closed (xs : List R) : Bool := xs.all fun r => (List.finRange n).all fun a => decide (δ r a ∈ xs)

theorem closed_iff (xs : List R) : closed δ xs = true ↔ ∀ r ∈ xs, ∀ a, δ r a ∈ xs := by
  simp only [closed,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]

def index (xs : List R) (r : R) (mem : r ∈ xs) : Fin xs.length := ⟨xs.idxOf r,List.idxOf_lt_length_of_mem mem⟩

theorem read_index (xs : List R) (r : R) (mem : r ∈ xs) : xs[index xs r mem] = r :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)

def compile (fuel : Nat) : Option (Table δ start) :=
  let xs := candidates δ start fuel
  if seed : start ∈ xs then
    if all : closed δ xs = true then
      let row (i : Fin xs.length) := Vector.ofFn fun (a : Fin n) =>
        index xs (δ xs[i] a) ((closed_iff δ xs).mp all _ (List.getElem_mem _) a)
      some {
        states := xs
        unique := Relation.saturateNames_unique _ _ _ (by simp)
        initial := index xs start seed
        rows := Vector.ofFn row
        initial_correct := read_index _ _ _
        rows_correct := by
          intro i a
          simpa only [Vector.getElem_ofFn,row] using
            read_index xs (δ xs[i] a) ((closed_iff δ xs).mp all _ (List.getElem_mem _) a)
        generated := candidates_reachable δ start fuel }
    else none
  else none

theorem compiles_iff (fuel : Nat) : (compile δ start fuel).isSome = true ↔ closed δ (candidates δ start fuel) = true := by
  simp only [compile,dite_eq_left (initial_mem δ start fuel)]
  split <;> simp_all

/-- A refusal identifies a missing successor of a reached state. It leaves
open what that successor or its descendants can observe. -/
theorem refused_iff (fuel : Nat) : compile δ start fuel = none ↔
    ∃ r ∈ candidates δ start fuel, ∃ a, δ r a ∉ candidates δ start fuel := by
  have yes := (compiles_iff δ start fuel).trans (closed_iff δ _)
  simpa using not_congr yes

theorem complete_of_closed {carrier : Finset R} (initial : start ∈ carrier)
    (stable : ∀ r ∈ carrier, ∀ a, δ r a ∈ carrier) {fuel : Nat} (enough : carrier.card ≤ fuel+1) :
    (compile δ start fuel).isSome = true := by
  apply (compiles_iff δ start fuel).mpr
  apply (closed_iff δ _).mpr
  let step := fun r => (next δ r).toFinset
  have includes : [start].toFinset ⊆ carrier := by simpa using initial
  have everywhere : ∀ r ∈ carrier, step r ⊆ carrier := by
    intro r inside q edge
    obtain ⟨a,rfl⟩ := (mem_next δ q r).mp (List.mem_toFinset.mp edge)
    exact stable _ inside a
  have done := Relation.saturateStep_saturate_of_carrier step carrier everywhere fuel [start].toFinset includes (by simpa using enough)
  have agrees : (candidates δ start fuel).toFinset = Relation.saturate step fuel [start].toFinset :=
    Relation.saturateNames_refines (next δ) _ _ (by simp)
  intro r present a
  apply List.mem_toFinset.mp
  rw [agrees,← done]
  exact Relation.mem_saturateStep.mpr (.inr ⟨r,agrees ▸ List.mem_toFinset.mpr present,
    List.mem_toFinset.mpr ((mem_next δ _ _).mpr ⟨a,rfl⟩)⟩)

theorem complete_finite [Fintype R] {fuel : Nat} (enough : Fintype.card R ≤ fuel+1) :
    (compile δ start fuel).isSome = true :=
  complete_of_closed δ start (Finset.mem_univ _) (fun _ _ _ => Finset.mem_univ _) (by simpa using enough)

theorem complete_reachable (finite : {r | Reachable δ start r}.Finite) :
    ∃ fuel, (compile δ start fuel).isSome = true := by
  classical
  let carrier := finite.toFinset
  have root : start ∈ carrier := finite.mem_toFinset.mpr ⟨[],rfl⟩
  apply Exists.intro carrier.card
  apply complete_of_closed δ start root _ (by omega)
  intro r inside a
  obtain ⟨w,rfl⟩ := finite.mem_toFinset.mp inside
  exact finite.mem_toFinset.mpr ⟨w ++ [a],by simp⟩

/-- Exactly the reachable memories can be numbered. No correspondence
between an unused integer and an unreachable source state is needed. -/
def Table.reachableEquiv {δ : R → Fin n → R} {start : R} (t : Table δ start) :
    Fin t.states.length ≃ {r // Reachable δ start r} :=
  (List.Nodup.getEquiv t.states t.unique).trans (Equiv.subtypeEquivRight t.mem_iff)

theorem eventually_compiles_iff :
    (∃ fuel, (compile δ start fuel).isSome = true) ↔ {r | Reachable δ start r}.Finite := by
  refine ⟨?_,complete_reachable δ start⟩
  rintro ⟨fuel,yes⟩
  obtain ⟨t,_⟩ := Option.isSome_iff_exists.mp yes
  exact t.states.finite_toSet.subset fun r reached => (t.mem_iff r).mpr reached

namespace Controls

/-- From zero the two letters advance around a three-state cycle or reset.
The ambient memory type is infinite. -/
def cycle (r : Nat) (a : Fin 2) : Nat := if a = 0 then (r+1) % 3 else 0

theorem cycle_budget : (compile cycle 0 1).isNone = true ∧
    ((compile cycle 0 2).map fun t => t.states.length) = some 3 := by decide +kernel

def cycleTable := (compile cycle 0 2).get (by decide +kernel)

theorem cycle_run : cycleTable.read (([0,0,1,0] : List (Fin 2)).foldl cycleTable.delta cycleTable.initial) = 1 ∧
    42 ∉ cycleTable.states := by decide +kernel

/-- There are no letters and no outgoing edges, so fuel zero suffices. -/
theorem empty_alphabet (r : Nat) : (compile (fun x (_ : Fin 0) => x+1) r 0).isSome = true := by
  apply (compiles_iff _ _ _).mpr
  apply (closed_iff _ _).mpr
  intro _ _ a; exact Fin.elim0 a

def tick (r : Nat) (_ : Fin 1) := r+1

theorem tick_refuses (fuel : Nat) : compile tick 0 fuel = none := by
  have every (r : Nat) : Reachable tick 0 r := by
    induction r with
    | zero => exact ⟨[],rfl⟩
    | succ r ih =>
      obtain ⟨w,ok⟩ := ih
      exact ⟨w ++ [0],by simp [ok,tick]⟩
  have no : ¬ ∃ k, (compile tick 0 k).isSome = true := by
    rw [eventually_compiles_iff]
    intro finite
    exact Set.infinite_univ (α := Nat) (finite.subset (fun r _ => every r))
  cases found : compile tick 0 fuel with
  | none => rfl
  | some t => exact (no ⟨fuel,by simp [found]⟩).elim

end Controls

end Mettapedia.Logic.ReachableMonitorTable
