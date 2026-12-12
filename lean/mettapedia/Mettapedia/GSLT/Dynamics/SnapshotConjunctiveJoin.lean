module

public import Mettapedia.GSLT.Dynamics.ConjunctiveReturnProjection

/-! Ordered conjunctive reads over retained occurrence postings. A capture's
ceiling and marks apply to every premise, including a premise opened later. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.SnapshotConjunctiveJoin

open ConjunctiveRegionProvenance GenericJoinRegions ConjunctiveRowMatching

structure Window where
  ceiling : Nat
  marked : Nat → Bool

def Window.visible (window : Window) (slot : Nat) : Bool :=
  decide (slot < window.ceiling) && !window.marked slot

variable {n : Nat} {Value Result : Type}

def capture (window : Window) (factor : Factor (Fin n) Value Nat) : Factor (Fin n) Value Nat :=
  { factor with rows := factor.rows.filter (fun row => window.visible row.1) }

theorem capture_append (window : Window) (factor : Factor (Fin n) Value Nat)
    (added : List (Nat × (Fin factor.arity → Value)))
    (fresh : ∀ row ∈ added, window.ceiling ≤ row.1) :
    capture window { factor with rows := factor.rows ++ added } = capture window factor := by
  have outside : added.filter (fun row => window.visible row.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row member
    simp [Window.visible, Nat.not_lt_of_ge (fresh row member)]
  simp [capture, List.filter_append, outside]

/-- A scan of postings in slot order stops at the first new occurrence. -/
theorem stop_at_ceiling {α : Type} (ceiling : Nat) (postings : List (Nat × α))
    (ordered : postings.Pairwise (fun a b => a.1 ≤ b.1)) :
    postings.takeWhile (fun row => decide (row.1 < ceiling)) =
      postings.filter (fun row => decide (row.1 < ceiling)) := by
  induction postings with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨le_after, ordered_tail⟩ := List.pairwise_cons.mp ordered
    by_cases h : row.1 < ceiling
    · simp [h, ih ordered_tail]
    · have outside : rest.filter (fun row => decide (row.1 < ceiling)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro next member
        have late : ceiling ≤ next.1 := (Nat.le_of_not_gt h).trans (le_after next member)
        simp [Nat.not_lt_of_ge late]
      simp [h, outside]

abbrev Select (n : Nat) (Value : Type) :=
  (factor : Factor (Fin n) Value Nat) → Environment n Value →
    (Nat × (Fin factor.arity → Value)) → Bool

variable [DecidableEq Value]

/-- A candidate selector narrows each scan under the bindings already made. -/
def indexed (select : Select n Value) (before : Environment n Value) :
    List (Factor (Fin n) Value Nat) → List (Environment n Value × List Nat)
  | [] => [(before, [])]
  | factor :: rest => (factor.rows.filter (select factor before)).flatMap fun row =>
      (bindFactor before factor row).toList.flatMap fun after =>
        (indexed select after rest).map fun result => (result.1, row.1 :: result.2)

private theorem flatMap_filter_empty {α β : Type} (items : List α) (take : α → Bool)
    (produce : α → List β) (empty : ∀ item ∈ items, take item = false → produce item = []) :
    (items.filter take).flatMap produce = items.flatMap produce := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      have tail := ih (fun other h => empty other (List.mem_cons_of_mem item h))
      cases used : take item with
      | true => simp [used, tail]
      | false => simp [used, tail, empty item (by simp) used]

/-- An indexed reader can drop any failed candidates and keeps the full
ordered answer stream, including repeated occurrences of equal facts. -/
theorem indexed_exact (select : Select n Value)
    (complete : ∀ (factor : Factor (Fin n) Value Nat) before row after, row ∈ factor.rows →
      bindFactor before factor row = some after → select factor before row = true)
    (before : Environment n Value) (factors : List (Factor (Fin n) Value Nat)) :
    indexed select before factors = ConjunctiveBindingJoin.run before factors := by
  induction factors generalizing before with
  | nil => rfl
  | cons factor rest ih =>
      simp only [indexed, ConjunctiveBindingJoin.run, ih]
      apply flatMap_filter_empty
      intro row member excluded
      cases matched : bindFactor before factor row with
      | none => simp
      | some found =>
        have admitted := complete factor before row found member matched
        simp [excluded] at admitted

theorem projected_exact (select : Select n Value)
    (complete : ∀ (factor : Factor (Fin n) Value Nat) before row after, row ∈ factor.rows →
      bindFactor before factor row = some after → select factor before row = true)
    (window : Window) (live : Fin n → Bool) (before : Environment n Value)
    (factors : List (Factor (Fin n) Value Nat))
    (resume : Environment n Value → List Nat → List Result)
    (qualified : ∀ a b, (∀ name, live name = true → a name = b name) →
      ∀ witnesses, resume a witnesses = resume b witnesses) :
    (indexed select before (factors.map (capture window))).flatMap (fun answer =>
      resume (ConjunctiveReturnProjection.receive live before answer.1) answer.2) =
    (ConjunctiveBindingJoin.run before (factors.map (capture window))).flatMap (fun answer =>
      resume answer.1 answer.2) := by
  rw [indexed_exact select complete]
  exact ConjunctiveReturnProjection.resume_projected live before _ resume qualified

namespace Controls

def fact (rows : List (Nat × (Fin 1 → Nat))) : Factor (Fin 1) Nat Nat :=
  ⟨1, fun _ => .variable 0, rows⟩

def witnessesAt (window : Window) : List (List Nat) :=
  (ConjunctiveBindingJoin.run (fun _ => none)
    ([fact [(0, fun _ => 7)], fact [(1, fun _ => 7), (2, fun _ => 7)]].map (capture window))).map Prod.snd

theorem pending_join_keeps_the_old_occurrence : witnessesAt ⟨2, fun _ => false⟩ = [[0, 1]] := by
  decide +kernel

theorem rebuilding_the_view_would_change_the_answer : witnessesAt ⟨3, (· == 1)⟩ = [[0, 2]] := by
  decide +kernel

theorem ceiling_is_observable : witnessesAt ⟨2, fun _ => false⟩ ≠ witnessesAt ⟨3, fun _ => false⟩ := by
  decide +kernel

theorem marks_are_observable : witnessesAt ⟨3, fun _ => false⟩ ≠ witnessesAt ⟨3, (· == 1)⟩ := by
  decide +kernel

end Controls

end Mettapedia.GSLT.Dynamics.SnapshotConjunctiveJoin
