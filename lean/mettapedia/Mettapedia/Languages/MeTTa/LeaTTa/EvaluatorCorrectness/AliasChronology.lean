import MettaHyperonFull.Core.Bindings
import Mettapedia.Data.List.FirstOccurrence

/-! The chronological endpoint stream is an ordered observation of a binding
frame. Its first occurrences determine the representative scan. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.LeaTTa

open Metta

private def relationEndpoints : BindingRel → List VarName
  | .eq left right => [right, left]
  | .val _ _ => []

/-- Every alias endpoint in chronological order, including its repeated occurrences. -/
def aliasChronology (bindings : Bindings) : List VarName :=
  bindings.reverse.flatMap relationEndpoints

theorem aliasChronology_append (front rear : Bindings) :
    aliasChronology (front ++ rear) = aliasChronology rear ++ aliasChronology front := by
  simp only [aliasChronology, List.reverse_append, List.flatMap_append]

/-- The native representative scan keeps each endpoint at its first occurrence. -/
theorem eqVarsInOrder_eq_firstOccurrences (bindings : Bindings) :
    bindings.eqVarsInOrder = (aliasChronology bindings).eraseDups := by
  have firsts := List.FirstOccurrence.foldl_eq_eraseDups_append ([] : List VarName)
    (aliasChronology bindings)
  simp only [List.eraseDups_nil, List.nil_append, aliasChronology, List.foldl_flatMap] at firsts
  rw [aliasChronology, ← firsts, Bindings.eqVarsInOrder]
  apply congrArg (fun step => bindings.reverse.foldl step [])
  funext seen relation
  cases relation <;> simp only [relationEndpoints, List.foldl_cons, List.foldl_nil, List.contains_iff_mem]

/-- A filtered representative scan depends on the selected subsequence of endpoints. -/
theorem filter_eqVarsInOrder (bindings : Bindings) (select : VarName → Bool) :
    bindings.eqVarsInOrder.filter select = ((aliasChronology bindings).filter select).eraseDups := by
  rw [eqVarsInOrder_eq_firstOccurrences, List.FirstOccurrence.filter_eraseDups]

theorem vars_mem_of_mem_aliasChronology {bindings : Bindings} {name : VarName}
    (listed : name ∈ aliasChronology bindings) : name ∈ bindings.vars := by
  obtain ⟨relation, occurs, endpoint⟩ := List.mem_flatMap.mp listed
  simp only [Bindings.vars, List.mem_eraseDups, List.mem_flatMap]
  refine ⟨relation, List.mem_reverse.mp occurs, ?_⟩
  cases relation with
  | val _ _ => exact (List.not_mem_nil endpoint).elim
  | eq left right => simpa [relationEndpoints, or_comm] using endpoint

theorem filter_aliasChronology_eq_nil {bindings : Bindings} {select : VarName → Bool}
    (outside : ∀ name ∈ bindings.vars, select name = false) :
    (aliasChronology bindings).filter select = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro name present
  exact Bool.eq_false_iff.mp (outside name (vars_mem_of_mem_aliasChronology present))

/-- Ordered selection retains exactly the component. If its root never occurs
in the chronology, the endpoint condition forces that component to be isolated. -/
theorem mem_orderedComponent_iff (order component : List VarName) {root : VarName}
    (rootInside : root ∈ component)
    (endpoints : ∀ name ∈ component, name ≠ root → name ∈ order ∧ root ∈ order)
    (name : VarName) : name ∈ (match order.filter component.contains with
      | [] => [root]
      | selected => selected) ↔ name ∈ component := by
  by_cases rootListed : root ∈ order
  · have covered : component ⊆ order := by
      intro key inside
      by_cases same : key = root
      · exact same ▸ rootListed
      · exact (endpoints key inside same).1
    have witness : root ∈ order.filter component.contains :=
      List.mem_filter.mpr ⟨rootListed, List.contains_iff_mem.mpr rootInside⟩
    cases selected : order.filter component.contains with
    | nil => exact (List.not_mem_nil (selected ▸ witness)).elim
    | cons first rest =>
        change name ∈ first :: rest ↔ name ∈ component
        rw [← selected, List.mem_filter, List.contains_iff_mem]
        exact ⟨And.right, fun inside => ⟨covered inside, inside⟩⟩
  · have isolated (key : VarName) (inside : key ∈ component) : key = root := by
      by_contra different
      exact rootListed (endpoints key inside different).2
    have empty : order.filter component.contains = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro key listed inside
      exact rootListed (isolated key (List.contains_iff_mem.mp inside) ▸ listed)
    rw [empty, List.mem_singleton]
    exact ⟨fun same => same ▸ rootInside, isolated name⟩

example : aliasChronology ([.eq "x" "y", .val "z" (.sym "value"), .eq "z" "x"] : Bindings) =
    ["x", "z", "y", "x"] := rfl

example : Bindings.eqVarsInOrder [.eq "x" "y", .eq "y" "x"] ≠
    Bindings.eqVarsInOrder [.eq "y" "x", .eq "x" "y"] := by decide +kernel

end Mettapedia.Languages.MeTTa.LeaTTa
