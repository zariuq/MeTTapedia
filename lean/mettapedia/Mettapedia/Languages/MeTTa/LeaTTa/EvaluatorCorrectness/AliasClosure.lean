module

public import MettaHyperonFull.Core.Bindings
public import Mathlib.Data.Finset.Card

/-! Ordered alias closure depends on the equality relations in a binding frame. -/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.LeaTTa

open Metta

/-- The equality relations, with their endpoints and original order retained. -/
def aliasEdges (bindings : Bindings) : List (VarName × VarName) :=
  bindings.filterMap fun
    | .eq left right => some (left, right)
    | .val _ _ => none

def addNeighbor (source target : VarName) (current : List VarName) : List VarName :=
  if current.contains source && !current.contains target then current ++ [target] else current

def stepEdge (current : List VarName) (edge : VarName × VarName) : List VarName :=
  addNeighbor edge.2 edge.1 (addNeighbor edge.1 edge.2 current)

/-- One saturation pass reads only the ordered alias edges. -/
theorem eqStep_edges (bindings : Bindings) (start : List VarName) :
    Bindings.eqStep bindings start = (aliasEdges bindings).foldl stepEdge start := by
  rw [Bindings.eqStep, aliasEdges, List.foldl_filterMap]
  apply congrArg (fun step => bindings.foldl step start)
  funext current relation
  cases relation <;> rfl

def orderEdge (current : List VarName) (edge : VarName × VarName) : List VarName :=
  let afterRight := if current.contains edge.2 then current else current ++ [edge.2]
  if afterRight.contains edge.1 then afterRight else afterRight ++ [edge.1]

/-- The representative order is a fold over the alias edges in replay order. -/
theorem eqVarsInOrder_edges (bindings : Bindings) :
    Bindings.eqVarsInOrder bindings = (aliasEdges bindings).reverse.foldl orderEdge [] := by
  rw [Bindings.eqVarsInOrder, aliasEdges, ← List.filterMap_reverse, List.foldl_filterMap]
  apply congrArg (fun step => bindings.reverse.foldl step [])
  funext current relation
  cases relation <;> rfl

def endpoints (edges : List (VarName × VarName)) : List VarName :=
  edges.flatMap fun edge => [edge.2, edge.1]

private def AddsFresh (allowed current next : List VarName) : Prop :=
  ∃ added, next = current ++ added ∧ ∀ name ∈ added, name ∈ allowed ∧ name ∉ current

private theorem addNeighbor_fresh (source target : VarName) (current : List VarName) :
    AddsFresh [target] current (addNeighbor source target current) := by
  unfold addNeighbor
  split
  · rename_i connects
    refine ⟨[target], rfl, ?_⟩
    intro name member
    have same := List.mem_singleton.mp member
    subst name
    refine ⟨by simp, ?_⟩
    intro already
    simp at connects
    exact connects.2 already
  · exact ⟨[], by simp, by simp⟩

private theorem AddsFresh.append {first second current middle next : List VarName}
    (left : AddsFresh first current middle) (right : AddsFresh second middle next) :
    AddsFresh (first ++ second) current next := by
  obtain ⟨added, rfl, firstFresh⟩ := left
  obtain ⟨later, rfl, secondFresh⟩ := right
  refine ⟨added ++ later, List.append_assoc _ _ _, ?_⟩
  intro name member
  rcases List.mem_append.mp member with early | late
  · exact ⟨List.mem_append_left _ (firstFresh name early).1, (firstFresh name early).2⟩
  · obtain ⟨permitted, fresh⟩ := secondFresh name late
    exact ⟨List.mem_append_right _ permitted, fun old => fresh (List.mem_append_left _ old)⟩

private theorem foldEdges_fresh (edges : List (VarName × VarName)) (current : List VarName) :
    AddsFresh (endpoints edges) current (edges.foldl stepEdge current) := by
  induction edges generalizing current with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons edge rest ih =>
    have head : AddsFresh [edge.2, edge.1] current (stepEdge current edge) :=
      (addNeighbor_fresh edge.1 edge.2 current).append
        (addNeighbor_fresh edge.2 edge.1 (addNeighbor edge.1 edge.2 current))
    exact head.append (ih (stepEdge current edge))

private def remaining (bindings : Bindings) (current : List VarName) : Finset VarName :=
  (endpoints (aliasEdges bindings)).toFinset \ current.toFinset

private theorem remaining_decreases {bindings : Bindings} {current : List VarName}
    (changed : Bindings.eqStep bindings current ≠ current) :
    (remaining bindings (Bindings.eqStep bindings current)).card <
      (remaining bindings current).card := by
  have extension : AddsFresh (endpoints (aliasEdges bindings)) current
      (Bindings.eqStep bindings current) := by
    rw [eqStep_edges]
    exact foldEdges_fresh _ _
  obtain ⟨added, newList, fresh⟩ := extension
  have subset : remaining bindings (Bindings.eqStep bindings current) ⊆ remaining bindings current := by
    intro name member
    simp only [remaining, Finset.mem_sdiff, List.mem_toFinset, newList, List.mem_append] at member ⊢
    exact ⟨member.1, fun old => member.2 (Or.inl old)⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset subset]
  cases added with
  | nil => exact (changed (by simpa using newList)).elim
  | cons head tail =>
      obtain ⟨permitted, notOld⟩ := fresh head (by simp)
      refine ⟨head, ?_, ?_⟩
      · simp [remaining, permitted, notOld]
      · simp [remaining, newList]

private theorem stable_after (bindings : Bindings) (fuel : Nat) (current : List VarName)
    (enough : (remaining bindings current).card ≤ fuel) :
    Bindings.eqStep bindings (Bindings.eqClassAux bindings fuel current) =
      Bindings.eqClassAux bindings fuel current := by
  induction fuel generalizing current with
  | zero =>
      change Bindings.eqStep bindings current = current
      by_contra changed
      have less := remaining_decreases changed
      omega
  | succ fuel ih =>
      by_cases stable : Bindings.eqStep bindings current = current
      · rw [Bindings.eqClassAux_of_stable _ _ stable, stable]
      · have less := remaining_decreases stable
        exact ih (Bindings.eqStep bindings current) (by omega)

private theorem eqClassAux_add (bindings : Bindings) (first second : Nat) (current : List VarName) :
    Bindings.eqClassAux bindings (first + second) current =
      Bindings.eqClassAux bindings second (Bindings.eqClassAux bindings first current) := by
  induction first generalizing current with
  | zero => simp [Bindings.eqClassAux]
  | succ first ih => simpa only [Nat.succ_add, Bindings.eqClassAux] using ih (Bindings.eqStep bindings current)

/-- The number of distinct names occurring as alias endpoints. -/
def aliasBound (bindings : Bindings) : Nat :=
  (endpoints (aliasEdges bindings)).toFinset.card

private theorem aliasBound_le (bindings : Bindings) : aliasBound bindings ≤ 2 * bindings.length := by
  have length : (endpoints (aliasEdges bindings)).length ≤ 2 * bindings.length := by
    induction bindings with
    | nil => simp [endpoints, aliasEdges]
    | cons relation rest ih =>
        cases relation <;> simp [endpoints, aliasEdges] at * <;> omega
  exact (List.toFinset_card_le _).trans length

/-- Saturation needs at most one pass per distinct alias endpoint. -/
theorem eqClass_eq_aliasBound (bindings : Bindings) (name : VarName) :
    Bindings.eqClass bindings name = Bindings.eqClassAux bindings (aliasBound bindings) [name] := by
  obtain ⟨extra, fuel⟩ := Nat.exists_eq_add_of_le (show aliasBound bindings ≤ 2 * bindings.length + 1 by
    have bound := aliasBound_le bindings
    omega)
  have remainingBound : (remaining bindings [name]).card ≤ aliasBound bindings :=
    Finset.card_le_card Finset.sdiff_subset
  unfold Bindings.eqClass
  rw [fuel, eqClassAux_add, Bindings.eqClassAux_of_stable _ _ (stable_after _ _ _ remainingBound)]

private theorem eqClassAux_eq_of_edges {left right : Bindings} (same : aliasEdges left = aliasEdges right)
    (fuel : Nat) (current : List VarName) :
    Bindings.eqClassAux left fuel current = Bindings.eqClassAux right fuel current := by
  induction fuel generalizing current with
  | zero => rfl
  | succ fuel ih =>
      have steps : Bindings.eqStep left current = Bindings.eqStep right current := by
        rw [eqStep_edges, eqStep_edges, same]
      simpa only [Bindings.eqClassAux, steps] using ih (Bindings.eqStep right current)

/-- Value relations do not change the ordered equality class, even though
they change the original interpreter's fuel bound. -/
theorem eqClassOrdered_eq_of_aliasEdges {left right : Bindings} (same : aliasEdges left = aliasEdges right)
    (name : VarName) : Bindings.eqClassOrdered left name = Bindings.eqClassOrdered right name := by
  have closure : Bindings.eqClass left name = Bindings.eqClass right name := by
    have bounds : aliasBound left = aliasBound right := by simp [aliasBound, same]
    rw [eqClass_eq_aliasBound, eqClass_eq_aliasBound, bounds, eqClassAux_eq_of_edges same]
  simp [Bindings.eqClassOrdered, eqVarsInOrder_edges, same, closure]

theorem eqClassOrdered_of_no_aliasEdges {bindings : Bindings} (empty : aliasEdges bindings = [])
    (name : VarName) : Bindings.eqClassOrdered bindings name = [name] :=
  (eqClassOrdered_eq_of_aliasEdges (right := []) empty name).trans rfl

/-- A single alias puts the query endpoint first, even in a frame with
arbitrarily many value relations. -/
theorem eqClassOrdered_of_singleAlias {bindings : Bindings} {rule query : VarName}
    (aliases : aliasEdges bindings = [(rule, query)]) (different : rule ≠ query)
    (name : VarName) : Bindings.eqClassOrdered bindings name =
      if name = rule ∨ name = query then [query, rule] else [name] := by
  have observed : aliasEdges bindings = aliasEdges [.eq rule query] := aliases
  rw [eqClassOrdered_eq_of_aliasEdges observed]
  by_cases asRule : name = rule
  · subst name
    simp [Bindings.eqClassOrdered, Bindings.eqVarsInOrder, Bindings.eqClass,
      Bindings.eqClassAux, Bindings.eqStep, different, Ne.symm different]
  · by_cases asQuery : name = query
    · subst name
      simp [Bindings.eqClassOrdered, Bindings.eqVarsInOrder, Bindings.eqClass,
        Bindings.eqClassAux, Bindings.eqStep, different]
    · simp [Bindings.eqClassOrdered, Bindings.eqVarsInOrder, Bindings.eqClass,
        Bindings.eqClassAux, Bindings.eqStep, asRule, asQuery,
        Ne.symm asRule, Ne.symm asQuery, different]

example : Bindings.eqClassOrdered [.eq "rule" "query", .val "query" (.sym "value")] "rule" =
    Bindings.eqClassOrdered [.eq "rule" "query"] "rule" := eqClassOrdered_eq_of_aliasEdges rfl _

example : Bindings.eqRepresentative [.eq "x" "y", .eq "q" "x"] "q" ≠
    Bindings.eqRepresentative [.eq "q" "x", .eq "x" "y"] "q" := by decide +kernel

example : aliasEdges [.val "q" (.sym "old")] = aliasEdges [.val "q" (.sym "new")] ∧
    Bindings.lookupVal [.val "q" (.sym "old")] "q" ≠
      Bindings.lookupVal [.val "q" (.sym "new")] "q" := by
  refine ⟨rfl, ?_⟩
  intro identical
  change some (Metta.Atom.sym "old") = some (.sym "new") at identical
  have distinct : ("old" : String) ≠ "new" := by decide +kernel
  exact distinct (Metta.Atom.sym.inj (Option.some.inj identical))

end Mettapedia.Languages.MeTTa.LeaTTa
