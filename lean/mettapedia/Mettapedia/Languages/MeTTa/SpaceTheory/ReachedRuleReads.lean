module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ProfiledRuleReads

/-!
# Authored clauses at a reached head

Keep the original head and body together with their binding mode and storage
origin. The query-local rank orders the read; it is not the identity of the
clause in an entered alternative.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleReads

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Atoms (Content content)
open ProfiledRuleReads (Admits Binding RuleForms bindingAt candidates headMatches
  selects selectsBinding binding_postings_merge)
open EquationCursorVisibility (Slice itinerary visit word projectVisit)
open EquationCursorEditTraces (View Erasure)

structure Clause where
  mode : Binding
  head : Atom
  body : Atom
  deriving DecidableEq

def Clause.syntax (clause : Clause) : Atom :=
  match clause.mode with
  | .unify => (Content.definition clause.head clause.body).syntax
  | .matchHead => (Content.directed clause.head clause.body).syntax

def read? (forms : RuleForms) (sameHead : String → String → Bool) (name : String)
    (atom : Atom) : Option Clause :=
  (ProfiledRuleReads.selectedRule? forms sameHead name atom).map
    (fun (mode, head, body) => ⟨mode, head, body⟩)

theorem read_mode (forms : RuleForms) (sameHead : String → String → Bool)
    (name : String) (atom : Atom) :
    (read? forms sameHead name atom).map Clause.mode = bindingAt forms sameHead name atom := by
  rw [read?, Option.map_map, bindingAt]
  rfl

theorem read_exact {forms : RuleForms} {sameHead : String → String → Bool}
    {name : String} {atom : Atom} {clause : Clause} :
    read? forms sameHead name atom = some clause ↔
      atom = clause.syntax ∧ Admits forms sameHead name atom clause.mode := by
  constructor
  · intro read
    have mode := read_mode forms sameHead name atom
    rw [read, Option.map_some] at mode
    refine ⟨?_, ProfiledRuleReads.bindingAt_exact.mp mode.symm⟩
    have roundTrip := Atoms.content_syntax atom
    cases decoded : content atom with
    | definition head body =>
      rw [decoded] at roundTrip
      simp only [read?, ProfiledRuleReads.selectedRule?, decoded] at read
      split at read
      · cases read
        exact roundTrip.symm
      · contradiction
    | directed head body =>
      rw [decoded] at roundTrip
      simp only [read?, ProfiledRuleReads.selectedRule?, decoded] at read
      split at read
      · cases read
        exact roundTrip.symm
      · contradiction
    | _ => simp [read?, ProfiledRuleReads.selectedRule?, decoded] at read
  · rintro ⟨rfl, admitted⟩
    have selected := ProfiledRuleReads.bindingAt_exact.mpr admitted
    cases clause with
    | mk mode head body =>
      cases mode <;>
        simpa [Clause.syntax, Content.syntax, bindingAt, read?, ProfiledRuleReads.selectedRule?, content]
          using selected

variable {Member Entry : Type}

abbrev Source (Member Entry : Type) := Member × Entry

def atOccurrence (forms : RuleForms) (sameHead : String → String → Bool)
    (name : String) (atomOf : Entry → Atom) (occ : Member × Nat × Entry) :
    Option (Source Member Entry × Clause) :=
  (read? forms sameHead name (atomOf occ.2.2)).map (fun c => ((occ.1, occ.2.2), c))

/-- Project admitted clauses from this slice. Selection and decoding are
the same operation in the direct scan, even for an empty answer. -/
def readSlice (forms : RuleForms) (sameHead : String → String → Bool) (name : String)
    (atomOf : Entry → Atom) (store : Member → List Entry) (slice : Slice Member) :
    List (Source Member Entry × Clause) :=
  projectVisit store (fun item => atOccurrence forms sameHead name atomOf (slice.member, item)) slice

theorem readSlice_selected (forms : RuleForms) (sameHead : String → String → Bool) (name : String)
    (atomOf : Entry → Atom) (store : Member → List Entry) (slice : Slice Member) :
    readSlice forms sameHead name atomOf store slice =
      (visit store (selects forms sameHead name atomOf) slice).filterMap
        (fun p => atOccurrence forms sameHead name atomOf (slice.member, p)) := by
  unfold readSlice
  apply EquationCursorVisibility.projectVisit_after_selection
  rintro ⟨rank, entry⟩ rejected
  unfold atOccurrence
  have mode := read_mode forms sameHead name (atomOf entry)
  cases found : read? forms sameHead name (atomOf entry) with
  | none => rfl
  | some clause =>
    simp [selects, ← mode, found] at rejected

def reached (forms : RuleForms) (sameHead : String → String → Bool)
    (name : String) (atomOf : Entry → Atom) (view : View Member Entry) :
    List (Source Member Entry × Clause) :=
  (itinerary view.store view.imported view.root view.links).flatMap
    (readSlice forms sameHead name atomOf view.store)

theorem reached_eq_candidates (forms : RuleForms) (sameHead : String → String → Bool)
    (name : String) (atomOf : Entry → Atom) (view : View Member Entry) :
    reached forms sameHead name atomOf view =
      (candidates forms sameHead name atomOf view).filterMap (atOccurrence forms sameHead name atomOf) := by
  simp only [reached, candidates, word, List.filterMap_flatMap, EquationMemberVisits.tag,
    List.filterMap_map, Function.comp_def]
  congr 1
  funext slice
  exact readSlice_selected forms sameHead name atomOf view.store slice

/-- Read the two postings without giving either binding mode precedence. -/
def fromPostings (forms : RuleForms) (sameHead : String → String → Bool)
    (name : String) (atomOf : Entry → Atom) (view : View Member Entry) :
    List (Source Member Entry × Clause) :=
  (itinerary view.store view.imported view.root view.links).flatMap fun slice =>
    let posting := fun mode => visit view.store (selectsBinding forms sameHead name atomOf mode) slice
    ((posting .unify).merge (posting .matchHead) (fun left right => left.1 ≤ right.1)).filterMap
      (fun p => atOccurrence forms sameHead name atomOf (slice.member, p))

theorem postings_exact (forms : RuleForms) (sameHead : String → String → Bool)
    (name : String) (atomOf : Entry → Atom) (view : View Member Entry) :
    fromPostings forms sameHead name atomOf view = reached forms sameHead name atomOf view := by
  simp only [fromPostings, binding_postings_merge, reached]
  congr 1
  funext slice
  exact (readSlice_selected forms sameHead name atomOf view.store slice).symm

theorem mem_exact (forms : RuleForms) (sameHead : String → String → Bool)
    (name : String) (atomOf : Entry → Atom) (view : View Member Entry)
    (member : Member) (entry : Entry) (clause : Clause) :
    ((member, entry), clause) ∈ reached forms sameHead name atomOf view ↔
      (∃ slice ∈ itinerary view.store view.imported view.root view.links,
        slice.member = member ∧ ∃ rank, slice.lower ≤ rank ∧ rank < slice.upper ∧
        (view.store member)[rank]? = some entry) ∧
      atomOf entry = clause.syntax ∧ Admits forms sameHead name (atomOf entry) clause.mode := by
  rw [reached_eq_candidates]
  constructor
  · intro found
    obtain ⟨⟨source, rank, e⟩, seen, decoded⟩ := List.mem_filterMap.mp found
    unfold atOccurrence at decoded
    cases parsed : read? forms sameHead name (atomOf e) with
    | none => simp [parsed] at decoded
    | some c =>
      simp only [parsed, Option.map_some, Option.some.injEq, Prod.mk.injEq] at decoded
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := decoded
      obtain ⟨slice, inPlan, space, lo, hi, _, raw⟩ :=
        (ProfiledRuleReads.candidates_exact view source rank e).mp seen
      exact ⟨⟨slice, inPlan, space, rank, lo, hi, raw⟩, read_exact.mp parsed⟩
  · rintro ⟨⟨slice, inPlan, space, rank, lo, hi, raw⟩, written, admitted⟩
    apply List.mem_filterMap.mpr
    refine ⟨(member, rank, entry), ?_, ?_⟩
    · exact (ProfiledRuleReads.candidates_exact view member rank entry).mpr
        ⟨slice, inPlan, space, lo, hi, ⟨clause.mode, admitted⟩, raw⟩
    · simp [atOccurrence, read_exact.mpr ⟨written, admitted⟩]

theorem erase_unselected [DecidableEq Member]
    (forms : RuleForms) (sameHead : String → String → Bool) (name : String)
    (atomOf : Entry → Atom) (view : View Member Entry) (edit : Erasure Member)
    (ready : EquationCursorEditTraces.Ready (selects forms sameHead name atomOf) view edit) :
    reached forms sameHead name atomOf (EquationCursorEditTraces.erase view edit) =
      reached forms sameHead name atomOf view := by
  rw [reached_eq_candidates, reached_eq_candidates,
    ProfiledRuleReads.erase_unselected forms sameHead name atomOf view edit ready, List.filterMap_map]
  apply List.filterMap_congr
  rintro ⟨source, rank, entry⟩ _
  rfl

end Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleReads
