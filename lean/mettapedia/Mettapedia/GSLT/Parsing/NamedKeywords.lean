module

public import Mettapedia.Machines.DependencyQueue

/-!
# Local keywords of a named parser

A category has a table of reserved words. A parser can be named
without being registered in any category. Its call extends that table
with all the words of the expressions reachable through its operands.
A repeated edge or a recursive definition does not add another copy.

The lookup lower bound is for unknown grammar rows. It includes a
leaf with no keywords. Even that row might have introduced a fresh
word. A previously computed summary changes this information model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.NamedKeywords

open Mettapedia.Machines.DependencyWalk
open Mettapedia.Machines.ReadOnlyQuery

variable {α κ : Type}

inductive Row (α κ : Type)
  | reserve (tokens : List κ)
  | follow (children : List α)
  deriving DecidableEq, Repr

def children : Row α κ → List α
  | .follow xs => xs
  | .reserve _ => []

def words : Row α κ → List κ
  | .reserve xs => xs
  | .follow _ => []

abbrev Table (α κ : Type) := α → Row α κ

def Visible (base : Finset κ) (u : Finset α) (roots : List α)
    (g : Table α κ) (tk : κ) :=
  tk ∈ base ∨ ∃ a, Reached (children ∘ g) u roots a ∧ tk ∈ words (g a)

abbrev Request (α κ : Type) := Program α (Row α κ) (Option (Finset κ))

/-- The answer must be available and exact for every table. -/
def Exact (base : Finset κ) (u : Finset α) (roots : List α) (p : Request α κ) :=
  ∀ g, ∃ localWords, (run g p).answer = some localWords ∧
    ∀ tk, tk ∈ localWords ↔ Visible base u roots g tk

variable [DecidableEq α] [DecidableEq κ]
    {g : Table α κ} {base : Finset κ} {u : Finset α} {roots : List α} {p : Request α κ}

def addWords (base : Finset κ) (rows : Reads α (Row α κ)) : Finset κ :=
  base ∪ (rows.flatMap fun r => words r.2).toFinset

def collect (base : Finset κ) (u : Finset α) (roots : List α) : Request α κ :=
  map (Option.map (addWords base)) (Queue.discover children u roots)

theorem collect_exact (base : Finset κ) (u : Finset α) (roots : List α) :
    Exact base u roots (collect base u roots) := by
  intro g
  obtain ⟨observed, _, members⟩ := Queue.exact children g u roots
  refine ⟨addWords base (run g (Queue.discover children u roots)).reads, ?_, ?_⟩
  · simp only [collect, run_map, observed, Option.map_some]
  · intro tk
    simp only [addWords, Finset.mem_union, List.mem_toFinset, List.mem_flatMap, Visible]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨pair, present, key⟩
      exact ⟨pair.1, (members _).mp (List.mem_map.mpr ⟨pair, present, rfl⟩),
        by rw [run_agrees _ _ pair present]; exact key⟩
    · rintro ⟨a, reachable, key⟩
      obtain ⟨pair, present, rfl⟩ := List.mem_map.mp ((members a).mpr reachable)
      exact ⟨pair, present, by rw [← run_agrees _ _ pair present]; exact key⟩

omit [DecidableEq κ] in
/-- A row is reached before it is read. Changing its contents cannot
remove the first route to that same row, even in a cycle. -/
theorem reached_edit {x : α} (atKey : Reached (children ∘ g) u roots x) (new : Row α κ) :
    Reached (children ∘ Function.update g x new) u roots x := by
  let next := children ∘ Function.update g x new
  suffices ∀ y, Reached (children ∘ g) u roots y →
      Reached next u roots y ∨ Reached next u roots x from (this x atKey).elim id id
  intro y route
  induction route with
  | root first inside => exact .inl (.root first inside)
  | @step a b _ link inside ih =>
    rcases ih with prev | reached
    · by_cases eq : a = x
      · exact .inr (eq ▸ prev)
      · exact .inl (.step prev (by simpa [next, Function.update_of_ne eq] using link) inside)
    · exact .inr reached

omit [DecidableEq κ] in
theorem must_inspect {tk : κ} {x : α} (correct : Exact base u roots p)
    (fresh : ¬ Visible base u roots g tk)
    (path : Reached (children ∘ g) u roots x) :
    x ∈ (run g p).reads.map Prod.fst := by
  by_contra miss
  let changed := Function.update g x (.reserve [tk])
  have unchanged : run changed p = run g p := by
    apply run_eq_of_agrees
    intro pair found
    have ne : pair.1 ≠ x := fun eq => miss (List.mem_map.mpr ⟨pair, found, eq⟩)
    exact (Function.update_of_ne ne _ _).trans (run_agrees g p pair found)
  have visible : Visible base u roots changed tk :=
    .inr ⟨x, reached_edit path _, by simp [changed, words]⟩
  obtain ⟨old, before, oldSpec⟩ := correct g
  obtain ⟨after, read, newSpec⟩ := correct changed
  rw [unchanged, before] at read
  cases read
  exact fresh ((oldSpec tk).mp ((newSpec tk).mpr visible))

/-- Optimal in row inspections. No bound on token length or lexical
matching cost is assumed here. -/
theorem minimum {tk : κ} (correct : Exact base u roots p)
    (fresh : ¬ Visible base u roots g tk) :
    (run g (collect base u roots)).reads.length ≤ (run g p).reads.length := by
  obtain ⟨_, distinct, members⟩ := Queue.exact children g u roots
  have sub : (run g (Queue.discover children u roots)).reads.map Prod.fst ⊆
      (run g p).reads.map Prod.fst :=
    fun a present => must_inspect correct fresh ((members a).mp present)
  simpa only [collect, run_map, List.length_map] using distinct.length_le_of_subset sub

end Mettapedia.GSLT.Parsing.NamedKeywords
