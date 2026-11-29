import Mettapedia.Languages.MeTTa.HE.RawMatchingDomain
import Mettapedia.Languages.MeTTa.OSLFCore.Subatoms

/-! Every raw request supplies the finite domain used in the convergence
proof. The actual checker receives only the request and its search depth. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawMatchingKeySearch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom subatomLists children_subatomLists subset_subatomLists)
open RawMatchingInventory (Alphabet Within duplicateSlots assignmentNames)
open RawMatchingSearch (Request)
open Spec.Match.Merge (Constraint)

private def maximum {A : Type*} (measure : A → Nat) (items : List A) : Nat :=
  (items.map measure).foldr max 0

private theorem le_maximum {A : Type*} (measure : A → Nat) {items : List A} {item : A} (present : item ∈ items) :
    measure item ≤ maximum measure items := by
  induction items with
  | nil => cases present
  | cons first rest ih =>
    change measure item ≤ max (measure first) (maximum measure rest)
    rcases List.mem_cons.mp present with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

private def arity : Atom → Nat
  | .expression args => args.length
  | _ => 0

private def variableName : Atom → Option String
  | .var name => some name
  | _ => none

private def assignmentTerms (slot : String × Atom) : List Atom := [.var slot.1, slot.2]
private def equalityTerms (edge : String × String) : List Atom := [.var edge.1, .var edge.2]

private def constraintTerms : Constraint → List Atom
  | .value name a => assignmentTerms (name, a)
  | .equality x y => equalityTerms (x, y)

private def recordTerms (record : Bindings) : List Atom :=
  record.assignments.flatMap assignmentTerms ++ record.equalities.flatMap equalityTerms

private structure Inputs where
  terms : List Atom
  seeds : List Bindings
  order : List Constraint
  initialArity : Nat

private def Inputs.support (i : Inputs) : List Atom :=
  i.terms ++ i.seeds.flatMap recordTerms ++ i.order.flatMap constraintTerms

private def Inputs.domain (i : Inputs) : Domain :=
  let atoms := subatomLists i.support
  ⟨⟨atoms.filterMap variableName, atoms, maximum (fun r => r.assignments.length) i.seeds⟩,
    max i.initialArity (maximum arity atoms), i.order.length,
    children_subatomLists i.support,
    fun member => Nat.le_trans (le_maximum arity member) (Nat.le_max_right ..),
    fun member => List.mem_filterMap.mpr ⟨_, member, rfl⟩⟩

variable {i : Inputs}

private theorem Inputs.sees {a : Atom} (present : a ∈ i.support) : a ∈ i.domain.alphabet.atoms :=
  subset_subatomLists _ present

private theorem Inputs.sees_term {a : Atom} (present : a ∈ i.terms) : a ∈ i.domain.alphabet.atoms :=
  i.sees (List.mem_append_left _ (List.mem_append_left _ present))

private theorem Inputs.sees_record {record : Bindings} (seed : record ∈ i.seeds) {a : Atom}
    (present : a ∈ recordTerms record) : a ∈ i.domain.alphabet.atoms :=
  i.sees (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨record, seed, present⟩)))

private theorem Inputs.sees_constraint {c : Constraint} (present : c ∈ i.order) {a : Atom}
    (member : a ∈ constraintTerms c) : a ∈ i.domain.alphabet.atoms :=
  i.sees (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, present, member⟩))

private theorem Inputs.record_fits {b : Bindings} (seed : b ∈ i.seeds) : Within i.domain.alphabet b := by
  constructor
  · intro slot stored
    have sees (a : Atom) (member : a ∈ assignmentTerms slot) : a ∈ i.domain.alphabet.atoms :=
      i.sees_record seed (List.mem_append_left _ (List.mem_flatMap.mpr ⟨slot, stored, member⟩))
    exact List.mem_product.mpr ⟨i.domain.names (sees _ List.mem_cons_self),
      sees _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · intro edge stored
    have sees (a : Atom) (member : a ∈ equalityTerms edge) : a ∈ i.domain.alphabet.atoms :=
      i.sees_record seed (List.mem_append_right _ (List.mem_flatMap.mpr ⟨edge, stored, member⟩))
    exact List.mem_product.mpr ⟨i.domain.names (sees _ List.mem_cons_self),
      i.domain.names (sees _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · have count := le_maximum (fun r : Bindings => r.assignments.length) seed
    exact Nat.le_trans (by simp [duplicateSlots, assignmentNames]) count

private theorem Inputs.order_fits (i : Inputs) : i.domain.ConstraintWord i.order := by
  refine ⟨?_, Nat.le_max_left ..⟩
  intro c present
  rw [Alphabet.constraints, List.mem_append]
  cases c with
  | value name a =>
    have label := i.domain.names (i.sees_constraint present (a := .var name) List.mem_cons_self)
    have value := i.sees_constraint present (a := a) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact .inl (List.mem_map.mpr ⟨(name, a), List.mem_product.mpr ⟨label, value⟩, rfl⟩)
  | equality left right =>
    have first := i.domain.names (i.sees_constraint present (a := .var left) List.mem_cons_self)
    have second := i.domain.names (i.sees_constraint present (a := .var right) (List.mem_cons_of_mem _ List.mem_cons_self))
    exact .inr (List.mem_map.mpr ⟨(left, right), List.mem_product.mpr ⟨first, second⟩, rfl⟩)

private def inputs : Request → Inputs
  | .atoms left right => ⟨[left, right], [], [], 0⟩
  | .children left right seed => ⟨left ++ right, [seed], [], max left.length right.length⟩
  | .merge left right => ⟨[], [left, right], [], 0⟩
  | .assign seed name value => ⟨[.var name, value], [seed], [], 0⟩
  | .equate seed left right => ⟨[.var left, .var right], [seed], [], 0⟩
  | .fold seed order => ⟨[], [seed], order, 0⟩

private theorem fits_inputs (q : Request) : (inputs q).domain.Fits q := by
  cases q with
  | atoms left right =>
    exact ⟨Inputs.sees_term (i := inputs (.atoms left right)) List.mem_cons_self,
      Inputs.sees_term (i := inputs (.atoms left right)) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | children left right seed =>
    let i := inputs (.children left right seed)
    have arityBound : i.initialArity ≤ i.domain.atomLimit :=
      Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
    exact ⟨⟨fun _ hit => i.sees_term (List.mem_append_left _ hit), Nat.le_trans (Nat.le_max_left ..) arityBound⟩,
      ⟨fun _ hit => i.sees_term (List.mem_append_right _ hit), Nat.le_trans (Nat.le_max_right ..) arityBound⟩,
      i.record_fits List.mem_cons_self⟩
  | merge left right =>
    let i := inputs (.merge left right)
    exact ⟨i.record_fits List.mem_cons_self, i.record_fits (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | assign seed name a =>
    let i := inputs (.assign seed name a)
    exact ⟨i.record_fits List.mem_cons_self, i.domain.names (i.sees_term List.mem_cons_self),
      i.sees_term (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | equate seed left right =>
    let i := inputs (.equate seed left right)
    exact ⟨i.record_fits List.mem_cons_self, i.domain.names (i.sees_term List.mem_cons_self),
      i.domain.names (i.sees_term (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | fold seed order =>
    let i := inputs (.fold seed order)
    exact ⟨i.record_fits List.mem_cons_self, i.order_fits⟩

/-- At sufficient depth the existing executable checker returns the
complete projected cover for every raw request. Its positive entries
still require exact original witnesses when replaying a source step. -/
theorem check_eventually (q : Request) :
    ∃ bound, ∀ depth, bound ≤ depth → ∃ cover, check depth q = some cover :=
  check_eventually_of_domain (fits_inputs q)

end Mettapedia.Languages.MeTTa.HE.RawMatchingKeySearch
