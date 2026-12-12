module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedAliasGuards

/-!
# When an edit to ground aliases leaves one lookup unchanged

An insertion can only grow an undirected equality class. For one
lookup, the exact condition for preserving that class is that no new
edge crosses its old boundary. An ordered lookup can survive even some
class growth, if the newly reachable keys have no written occurrences
in the catalogue being observed. This does not freeze future matching
or authorize reuse after edits to the catalogue itself.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.AliasComponentReuse

open Relation (EqvGen)
open PeTTaRetainedAliasGuards (offers)
open Mettapedia.GSLT.Contracts.ScopedAliasDispatch (lookup_index)

variable {Key Entry : Type}

def inserted (old extra : Key → Key → Prop) (a b : Key) : Prop := old a b ∨ extra a b

private theorem component_increases (old extra : Key → Key → Prop) :
    EqvGen old ≤ EqvGen (inserted old extra) :=
  EqvGen.mono (fun _ _ h => Or.inl h)

private theorem path_preserves {graph : Key → Key → Prop} (marked : Key → Prop)
    (same : ∀ a b, graph a b → (marked a ↔ marked b)) {a b : Key}
    (path : EqvGen graph a b) : marked a ↔ marked b := by
  induction path with
  | rel left right edge => exact same left right edge
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def inside (graph : Key → Key → Prop) (marked : Key → Prop) (a b : Key) : Prop :=
  graph a b ∧ marked a ∧ marked b

private theorem restrict_path {graph : Key → Key → Prop} (marked : Key → Prop)
    (same : ∀ a b, graph a b → (marked a ↔ marked b)) {a b : Key}
    (path : EqvGen graph a b) (starts : marked a) : EqvGen (inside graph marked) a b := by
  induction path with
  | rel left right edge =>
    exact .rel _ _ ⟨edge, starts, (same left right edge).mp starts⟩
  | refl => exact .refl _
  | symm _ _ prior ih =>
    exact .symm _ _ (ih ((path_preserves marked same prior).mpr starts))
  | trans _ _ _ prior _ ih₁ ih₂ =>
    exact .trans _ _ _ (ih₁ starts) (ih₂ ((path_preserves marked same prior).mp starts))

/-- For an arbitrary edit, the old class is exactly retained iff the new
graph neither crosses its boundary nor disconnects any of its members
inside that boundary. The second conjunct is essential for deletions. -/
theorem arbitrary_edit_preserves_iff (old next : Key → Key → Prop) (query : Key) :
    (∀ x, EqvGen next query x ↔ EqvGen old query x) ↔
      (∀ a b, next a b → (EqvGen old query a ↔ EqvGen old query b)) ∧
      (∀ x, EqvGen old query x → EqvGen (inside next (EqvGen old query)) query x) := by
  constructor
  · intro retained
    have boundary : ∀ a b, next a b → (EqvGen old query a ↔ EqvGen old query b) := by
      intro a b edge
      have step : EqvGen next a b := .rel _ _ edge
      exact ⟨fun left => (retained b).mp (.trans _ _ _ ((retained a).mpr left) step),
        fun right => (retained a).mp (.trans _ _ _ ((retained b).mpr right) (.symm _ _ step))⟩
    exact ⟨boundary, fun x member =>
      restrict_path (EqvGen old query) boundary ((retained x).mpr member) (.refl query)⟩
  · rintro ⟨boundary, connected⟩ x
    exact ⟨fun path => (path_preserves (EqvGen old query) boundary path).mp (.refl query),
           fun member => EqvGen.mono (fun _ _ edge => edge.1) _ _ (connected x member)⟩

/-- Changes confined to edges outside the old component are irrelevant,
including removal. This is a sufficient edit test without requiring a
new computation of the whole graph. -/
theorem edits_outside_component (old next : Key → Key → Prop) (query : Key)
    (agree : ∀ a b, EqvGen old query a ∨ EqvGen old query b → (old a b ↔ next a b)) :
    ∀ x, EqvGen next query x ↔ EqvGen old query x := by
  have old_closed : ∀ a b, old a b → (EqvGen old query a ↔ EqvGen old query b) := by
    intro a b edge
    have step : EqvGen old a b := .rel _ _ edge
    exact ⟨fun left => .trans _ _ _ left step, fun right => .trans _ _ _ right (.symm _ _ step)⟩
  apply (arbitrary_edit_preserves_iff old next query).mpr
  constructor
  · intro a b edge
    exact ⟨fun left => (old_closed a b ((agree a b (Or.inl left)).mpr edge)).mp left,
           fun right => (old_closed a b ((agree a b (Or.inr right)).mpr edge)).mpr right⟩
  · intro x member
    apply EqvGen.mono _ _ _ (restrict_path (EqvGen old query) old_closed member (.refl query))
    intro a b edge
    exact ⟨(agree a b (Or.inl edge.2.1)).mp edge.1, edge.2⟩

/-- This is both necessary and sufficient on an insertion batch. It
allows edits inside and outside the component, not through its boundary. -/
theorem component_preserved_iff (old extra : Key → Key → Prop) (query : Key) :
    (∀ x, EqvGen (inserted old extra) query x ↔ EqvGen old query x) ↔
      ∀ a b, extra a b → (EqvGen old query a ↔ EqvGen old query b) := by
  constructor
  · intro unchanged a b edge
    have joined : EqvGen (inserted old extra) a b := .rel _ _ (Or.inr edge)
    exact ⟨fun left => (unchanged b).mp (.trans _ _ _ (component_increases old extra _ _ left) joined),
           fun right => (unchanged a).mp (.trans _ _ _ (component_increases old extra _ _ right)
             (.symm _ _ joined))⟩
  · intro boundary x
    refine ⟨fun path => (path_preserves (EqvGen old query) ?_ path).mp (.refl query),
             component_increases old extra _ _⟩
    intro a b edge
    rcases edge with edge | added
    · have step : EqvGen old a b := .rel _ _ edge
      exact ⟨fun left => .trans _ _ _ left step,
             fun right => .trans _ _ _ right (.symm _ _ step)⟩
    · exact boundary a b added

variable [DecidableEq Key]

/-- The observed ordered word needs only the membership of the stored
heads, not a byte-identical normalizer or a whole-program clock. -/
theorem same_word_iff (old live : Key → Key) (head : Entry → Key)
    (query : Key) (catalogue : List Entry) :
    offers old head query catalogue = offers live head query catalogue ↔
      ∀ e ∈ catalogue, old (head e) = old query ↔ live (head e) = live query := by
  simp only [offers, lookup_index]
  constructor
  · intro equal e inWord
    constructor
    · intro oldHit
      have selected : e ∈ catalogue.filter (fun r => decide (old (head r) = old query)) :=
        List.mem_filter.mpr ⟨inWord, decide_eq_true oldHit⟩
      rw [equal] at selected
      exact of_decide_eq_true (List.mem_filter.mp selected).2
    · intro liveHit
      have selected : e ∈ catalogue.filter (fun r => decide (live (head r) = live query)) :=
        List.mem_filter.mpr ⟨inWord, decide_eq_true liveHit⟩
      rw [← equal] at selected
      exact of_decide_eq_true (List.mem_filter.mp selected).2
  · intro stationary
    apply List.filter_congr
    intro e present
    simp only [decide_eq_decide]
    exact stationary e present

theorem reuse_when_insertions_stay_on_each_side (old extra : Key → Key → Prop)
    (first next : Key → Key) (head : Entry → Key) (query : Key) (catalogue : List Entry)
    (first_exact : ∀ x, EqvGen old query x ↔ first x = first query)
    (next_exact : ∀ x, EqvGen (inserted old extra) query x ↔ next x = next query)
    (boundary : ∀ a b, extra a b → (EqvGen old query a ↔ EqvGen old query b)) :
    offers first head query catalogue = offers next head query catalogue := by
  apply (same_word_iff ..).mpr
  intro e _
  rw [← first_exact, ← next_exact]
  exact ((component_preserved_iff old extra query).mpr boundary _).symm

/-- A fixed alias class still consults the declarations of all its
members. A newly appended occurrence can be ignored precisely when it
does not match the query's normalized head. -/
theorem reuse_after_append_iff (normalize : Key → Key) (head : Entry → Key)
    (query : Key) (catalogue added : List Entry) :
    offers normalize head query (catalogue ++ added) = offers normalize head query catalogue ↔
      ∀ e ∈ added, normalize (head e) ≠ normalize query := by
  simp only [offers, lookup_index, List.filter_append]
  constructor
  · intro stationary e present equals
    have empty : added.filter (fun r => decide (normalize (head r) = normalize query)) = [] :=
      List.append_cancel_left (stationary.trans (List.append_nil _).symm)
    have selected : e ∈ added.filter (fun r => decide (normalize (head r) = normalize query)) :=
      List.mem_filter.mpr ⟨present, decide_eq_true equals⟩
    rw [empty] at selected
    contradiction
  · intro missed
    have empty : added.filter (fun r => decide (normalize (head r) = normalize query)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e selected
      obtain ⟨present, equals⟩ := List.mem_filter.mp selected
      exact missed e present (of_decide_eq_true equals)
    simp [empty]

section Controls

def separate : Bool → Bool → Prop := fun _ _ => False
def join : Bool → Bool → Prop := fun a b => a = false ∧ b = true

theorem crossing_changes_component :
    EqvGen (inserted separate join) false true ∧ ¬ EqvGen separate false true := by
  constructor
  · exact .rel _ _ (Or.inr ⟨rfl, rfl⟩)
  · intro path
    have held := path_preserves (fun b => b = false)
      (fun a b edge => False.elim (show False from edge)) path
    exact Bool.noConfusion (held.mp rfl)

theorem deletion_can_disconnect_without_crossing :
    (∀ a b, separate a b → (EqvGen join false a ↔ EqvGen join false b)) ∧
    ¬ (∀ x, EqvGen separate false x ↔ EqvGen join false x) := by
  refine ⟨fun _ _ edge => False.elim edge, ?_⟩
  intro unchanged
  exact crossing_changes_component.2 ((unchanged true).mpr (.rel _ _ ⟨rfl, rfl⟩))

theorem class_growth_can_still_leave_issued_word_unchanged :
    offers id Prod.fst false [(false, 0), (false, 0)] =
      offers (fun _ : Bool => false) Prod.fst false [(false, 0), (false, 0)] ∧
    offers id Prod.fst false [(false, 0), (true, 1)] ≠
      offers (fun _ : Bool => false) Prod.fst false [(false, 0), (true, 1)] := by
  decide_cbv

theorem different_written_head_can_extend_an_unchanged_alias_class :
    (true : Bool) ≠ false ∧
      offers (fun _ : Bool => false) Prod.fst false [(false, 0), (true, 1)] ≠
        offers (fun _ : Bool => false) Prod.fst false [(false, 0)] := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.AliasComponentReuse
