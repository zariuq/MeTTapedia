module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleReads
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Visible rule occurrences of a reached head

The observation includes the resolved name class, each visible member
and the entire selected part of every slice, even an empty one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleReplay

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (Program Reads Observation checkReads checkReads_iff
  run run_eq_of_agrees flatTraverse run_flatTraverse)
open ProfiledRuleReads (RuleForms selects)
open ReachedRuleReads (Clause Source reached readSlice readSlice_selected)
open EquationCursorVisibility (Slice regionKeys sliceAt visit)
open EquationCursorEditTraces (View)

variable {Member Entry : Type}

abbrev Rules (Member Entry : Type) := List (Source Member Entry × Clause)

structure World (Member Entry : Type) where
  forms : RuleForms
  /-- Peers of the requested name supplied by the resolved alias class. -/
  aliases : String → List String
  visible : View Member Entry

def sameHead (aliases : List String) (written requested : String) : Bool :=
  written == requested || aliases.contains written

/-- A member's own portion or (for the root) its imported prefix.
The endpoints are obtained at the current cut, not saved as raw ranks. -/
abbrev sliceOf (view : View Member Entry) : Member → Bool → Slice Member :=
  sliceAt view.store view.imported

inductive Read (Member : Type) where
  | forms
  | resolved (name : String)
  | rules (directional namedOnly : Bool) (name : String) (aliases : List String)
      (member : Member) (importedPart : Bool)
  deriving DecidableEq

inductive Seen (Member Entry : Type) where
  | forms (directional namedOnly : Bool)
  | resolved (root : Member) (links : List Member) (aliases : List String)
  | rules (word : Rules Member Entry)
  deriving DecidableEq

def readRegion (atomOf : Entry → Atom) (view : View Member Entry)
    (forms : RuleForms) (name : String) (aliases : List String) (s : Slice Member) :
    Rules Member Entry :=
  readSlice forms (sameHead aliases) name atomOf view.store s

def viewAt (atomOf : Entry → Atom) (world : World Member Entry) : Read Member → Seen Member Entry
  | .forms => .forms world.forms.directional world.forms.namedOnly
  | .resolved name => .resolved world.visible.root world.visible.links (world.aliases name)
  | .rules directed named name aliases member importedPart =>
      .rules (readRegion atomOf world.visible ⟨directed, named⟩ name aliases
        (sliceOf world.visible member importedPart))

def query (name : String) : Program (Read Member) (Seen Member Entry) (Rules Member Entry) :=
  .read .forms fun
    | .forms directional namedOnly => .read (.resolved name) fun
        | .resolved root links peers =>
          flatTraverse (regionKeys root links) (fun (member, importedPart) =>
            .read (.rules directional namedOnly name peers member importedPart) fun
              | .rules word => .pure word
              | _ => .pure [])
        | _ => .pure []
    | _ => .pure []

private theorem keys_give_itinerary (view : View Member Entry) :
    (regionKeys view.root view.links).map (fun p => sliceOf view p.1 p.2) =
      EquationCursorVisibility.itinerary view.store view.imported view.root view.links :=
  rfl

theorem query_exact (atomOf : Entry → Atom) (world : World Member Entry) (name : String) :
    (run (viewAt atomOf world) (query name)).answer =
      reached world.forms (sameHead (world.aliases name)) name atomOf world.visible := by
  unfold query
  simp only [run, viewAt, run_flatTraverse]
  unfold reached
  rw [← keys_give_itinerary world.visible, List.flatMap_map]
  rfl

theorem replay_exact [DecidableEq Member] [DecidableEq Entry] (atomOf : Entry → Atom)
    (first current : World Member Entry) (name : String)
    (valid : checkReads (viewAt atomOf current) (run (viewAt atomOf first) (query name)).reads = true) :
    reached current.forms (sameHead (current.aliases name)) name atomOf current.visible =
      reached first.forms (sameHead (first.aliases name)) name atomOf first.visible := by
  rw [← query_exact atomOf current, ← query_exact atomOf first]
  exact congrArg Observation.answer
    (run_eq_of_agrees (viewAt atomOf first) (viewAt atomOf current) (query name)
      ((checkReads_iff _ _).mp valid))

theorem check_exact [DecidableEq Member] [DecidableEq Entry] (atomOf : Entry → Atom)
    (first current : World Member Entry) (name : String) :
    checkReads (viewAt atomOf current) (run (viewAt atomOf first) (query name)).reads = true ↔
      current.forms.directional = first.forms.directional ∧
      current.forms.namedOnly = first.forms.namedOnly ∧
      current.visible.root = first.visible.root ∧ current.visible.links = first.visible.links ∧
      current.aliases name = first.aliases name ∧
      ∀ p ∈ regionKeys first.visible.root first.visible.links,
        readRegion atomOf current.visible first.forms name (first.aliases name)
            (sliceOf current.visible p.1 p.2) =
          readRegion atomOf first.visible first.forms name (first.aliases name)
            (sliceOf first.visible p.1 p.2) := by
  let regions := regionKeys first.visible.root first.visible.links
  let key := fun p : Member × Bool => Read.rules first.forms.directional first.forms.namedOnly
    name (first.aliases name) p.1 p.2
  have observations :
      (run (viewAt atomOf first) (query name)).reads =
        Mettapedia.Machines.ReadOnlyQuery.samples (viewAt atomOf first)
          (.forms :: .resolved name :: regions.map key) := by
    simp only [query, run, viewAt, Mettapedia.Machines.ReadOnlyQuery.run_flatTraverse_reads,
      Mettapedia.Machines.ReadOnlyQuery.samples, List.map_cons, List.map_map, regions, key]
    rw [← List.map_eq_flatMap]
    rfl
  rw [checkReads_iff, observations, Mettapedia.Machines.ReadOnlyQuery.agrees_samples_iff]
  simp only [List.forall_mem_cons, List.forall_mem_map, viewAt, Seen.forms.injEq, Seen.resolved.injEq,
    Seen.rules.injEq, key, regions, and_assoc]

end Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleReplay
