module

public import Mathlib.Data.Fintype.Card
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay

/-! # Finite demand-driven tabling

Start with a requested call. Repeatedly register a required call or add a
new answer supported by the current table. On finite request and value
domains each addition spends one element of a finite capacity. The final
table is closed and gives precisely the least-model answers at every
registered request, including requests with no answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay

open CallReturn

variable {Request Value Test RuleId : Type} [DecidableEq Request] [DecidableEq Value]
variable {P : Program Request Value Test RuleId}
variable (plan : SharedCalls.Effective P)

private def candidates (table : Snapshot Request Value) : List (Entry Request Value) :=
  table.requests.flatMap fun q =>
    let body := scan plan table.read q
    body.requests.map Entry.demand ++ body.replies.map (Entry.publish q)

private def advance (table : Snapshot Request Value) : Option (Snapshot Request Value) :=
  (candidates plan table).findSome? (accept plan table)

private theorem closed_of_done {table : Snapshot Request Value} (done : advance plan table = none) :
    checkClosed plan table = true := by
  have failed := List.findSome?_eq_none_iff.mp done
  apply List.all_eq_true.mpr
  intro q asked
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro sub occurs
    by_cases present : sub ∈ table.requests
    · simpa using present
    · have action : Entry.demand sub ∈ candidates plan table :=
        List.mem_flatMap.mpr ⟨q, asked, List.mem_append_left _ (List.mem_map_of_mem occurs)⟩
      have invalid := failed _ action
      simp [accept, present] at invalid
  · apply List.all_eq_true.mpr
    intro value occurs
    by_cases present : value ∈ table.read q
    · simpa using present
    · have absent : (q, value) ∉ table.publications :=
        fun known => present ((Snapshot.mem_read table q value).mpr known)
      have action : Entry.publish q value ∈ candidates plan table :=
        List.mem_flatMap.mpr ⟨q, asked, List.mem_append_right _ (List.mem_map_of_mem occurs)⟩
      have invalid := failed _ action
      simp [accept, asked, absent, occurs] at invalid

private def factCount (table : Snapshot Request Value) : Nat :=
  table.requests.length + table.publications.length

private theorem accept_grows {before after : Snapshot Request Value} {entry : Entry Request Value}
    (accepted : accept plan before entry = some after) :
    before.requests ⊆ after.requests ∧ factCount after = factCount before + 1 := by
  cases entry with
  | demand q =>
    by_cases seen : q ∈ before.requests
    · simp [accept, seen] at accepted
    · simp [accept, seen] at accepted
      subst after
      refine ⟨fun _ member => List.mem_cons_of_mem _ member, ?_⟩
      simp only [factCount, List.length_cons]
      omega
  | publish q v =>
    by_cases seen : q ∈ before.requests ∧ (q, v) ∉ before.publications ∧ v ∈ (scan plan before.read q).replies
    · simp [accept, seen] at accepted
      subst after
      exact ⟨List.Subset.refl _, by simp [factCount, Nat.add_assoc]⟩
    · simp [accept, seen] at accepted

private def saturateFrom : Nat → Snapshot Request Value → Snapshot Request Value
  | 0, table => table
  | fuel + 1, table =>
      match advance plan table with
      | none => table
      | some next => saturateFrom fuel next

variable [Fintype Request] [Fintype Value]

private def capacity : Nat := Fintype.card Request + Fintype.card (Request × Value)

private theorem factCount_le {table : Snapshot Request Value} (registry : table.Registry) :
    factCount table ≤ capacity (Request := Request) (Value := Value) := by
  have requests := Finset.card_le_univ table.requests.toFinset
  have replies := Finset.card_le_univ table.publications.toFinset
  rw [List.toFinset_card_of_nodup registry.requests] at requests
  rw [List.toFinset_card_of_nodup registry.publications] at replies
  exact Nat.add_le_add requests replies

private theorem saturateFrom_spec (fuel : Nat) (table : Snapshot Request Value)
    (registry : table.Registry) (sound : Supported P table)
    (room : capacity (Request := Request) (Value := Value) ≤ factCount table + fuel) :
    let final := saturateFrom plan fuel table
    checkClosed plan final = true ∧ Supported P final ∧ table.requests ⊆ final.requests := by
  induction fuel generalizing table with
  | zero =>
    cases step : advance plan table with
    | none => exact ⟨closed_of_done plan step, sound, List.Subset.refl _⟩
    | some after =>
      obtain ⟨entry, _, accepted⟩ := List.exists_of_findSome?_eq_some step
      have upper := factCount_le (accept_registry plan registry accepted)
      have grows := (accept_grows plan accepted).2
      omega
  | succ fuel ih =>
    cases step : advance plan table with
    | none => simpa [saturateFrom, step] using
        (show checkClosed plan table = true ∧ Supported P table ∧ table.requests ⊆ table.requests from
          ⟨closed_of_done plan step, sound, List.Subset.refl _⟩)
    | some after =>
      obtain ⟨entry, _, accepted⟩ := List.exists_of_findSome?_eq_some step
      obtain ⟨retained, grows⟩ := accept_grows plan accepted
      obtain ⟨done, derived, demands⟩ := ih after (accept_registry plan registry accepted)
        (accept_supported plan sound accepted) (by omega)
      have keeps : table.requests ⊆ (saturateFrom plan fuel after).requests := by
        intro q present
        exact demands (retained present)
      rw [saturateFrom, step]
      exact ⟨done, derived, keeps⟩

/-- Evaluate a single demand by saturating its table. -/
@[no_expose] def tabulate (root : Request) : Snapshot Request Value :=
  saturateFrom plan (capacity (Request := Request) (Value := Value)) ⟨[root], []⟩

theorem tabulate_spec (root : Request) :
    let table := tabulate plan root
    checkClosed plan table = true ∧ Supported P table ∧ root ∈ table.requests := by
  obtain ⟨closed, sound, keeps⟩ := saturateFrom_spec plan (capacity (Request := Request) (Value := Value)) ⟨[root], []⟩
    ⟨by simp, by simp, by simp⟩ (fun _ _ found => by simp [Snapshot.read] at found) (by simp [factCount])
  exact ⟨closed, sound, keeps (show root ∈ [root] from by simp)⟩

theorem mem_tabulate_iff_leastModel (root : Request) (value : Value) :
    value ∈ (tabulate plan root).read root ↔ P.leastModel root value :=
  tabled_iff_leastModel plan (tabulate_spec plan root).2.1 (tabulate_spec plan root).1
    (tabulate_spec plan root).2.2 value

private def rules (q : Bool) : List (Unit × Body Bool Unit Unit) :=
  if q then [((), .yield ())] else [((), .invoke false .yield)]

private def withCycle : Program Bool Unit Unit Unit where
  entry q r b := (r, b) ∈ rules q
  holds := fun _ => True

private def withCycleEffective : SharedCalls.Effective withCycle where
  entries := rules
  entry_iff := Iff.rfl
  test := fun _ => true
  test_iff := by simp [withCycle]

example : (tabulate withCycleEffective true).read true = [()] := rfl

-- A circular premise can generate arbitrarily deep attempted proofs.
-- It still leaves a completed empty table.
example : (tabulate withCycleEffective false).read false = [] ∧
    checkClosed withCycleEffective (tabulate withCycleEffective false) = true := ⟨rfl, rfl⟩

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay
