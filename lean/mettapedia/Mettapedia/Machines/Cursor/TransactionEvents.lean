module

public import Mettapedia.Machines.Cursor.ScopedPublication

/-!
# Transaction events on an ordered occurrence store

A savepoint owns a sequence of live edits. Successful children contribute
their edits to the parent's sequence. Failed children contribute none.
For any one birth, the only nonempty local histories are one addition,
one removal, or an addition followed by removal. Removing an inherited
occurrence may cancel an addition one level up.

This section concerns dynamic row events. The decision to publish may
depend on the whole proposed state, including edits that follow a given
event. The notification test here is a pure predicate on that state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.TransactionEvents

open ScopedPublication StampedSnapshots

variable {V : Type}

inductive Action (V : Type) where
  | add (front : Bool) (value : V)
  | remove
  deriving DecidableEq

abbrev Event (V : Type) := Nat × Action V

def history (log : List (Event V)) (i : Nat) : List (Action V) :=
  (log.filter fun e => e.1 == i).map Prod.snd

inductive Local : Option (Nat × V) → List (Action V) → Prop
  | untouched (old) : Local old []
  | new (front value) : Local none [.add front value]
  | gone (old) : Local (some old) [.remove]
  | cancelled (front value) : Local none [.add front value, .remove]

def legal (s : Store V) (log : List (Event V)) : Prop :=
  ∀ i, Local (atTime s s.clock i) (history log i)

def change : Action V → Edit V
  | .add _ value => .place value
  | .remove => .retire

def changes (log : List (Event V)) : Changes V :=
  fun i => (history log i).foldl (fun c act => c.thenEdit (change act)) .keep

def adds : Action V → Bool
  | .add .. => true
  | .remove => false

/-- Look for the opposing action on the same occurrence. -/
def survives (log : List (Event V)) (e : Event V) : Bool :=
  !(history log e.1).any (fun other => adds other != adds e.2)

def deliveries (log : List (Event V)) := log.filter (survives log)

/-- An independent test compares visibility before and after the batch. -/
def changed (s : Store V) (log : List (Event V)) (e : Event V) : Bool :=
  (atTime s s.clock e.1).isSome !=
    (atTime (publish s (changes log)) (s.clock + 1) e.1).isSome

theorem survives_iff_changed {s : Store V} {log : List (Event V)}
    (settled : Settled s) (ok : legal s log) (e : Event V) (mem : e ∈ log) :
    survives log e = changed s log e := by
  have inside : e.2 ∈ history log e.1 :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem, by simp⟩, rfl⟩
  rw [survives, changed, reads_published _ _ settled, changes]
  have valid := ok e.1
  generalize history log e.1 = hs at inside valid ⊢
  generalize atTime s s.clock e.1 = old at valid ⊢
  cases valid with
  | untouched => cases inside
  | new | gone =>
    rw [List.mem_singleton.mp inside]
    rfl
  | cancelled =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with h | h <;> rw [h] <;> rfl

theorem ordered_delivery {s : Store V} {log : List (Event V)}
    (settled : Settled s) (ok : legal s log) :
    deliveries log = log.filter (changed s log) := by
  exact List.filter_congr fun e he => survives_iff_changed settled ok e he

/-- The order on either side of a nested commit is preserved. Its
survival decision uses the enclosing history on both sides. -/
theorem child_boundary (before child after : List (Event V)) :
    let test := survives (before ++ child ++ after)
    deliveries (before ++ child ++ after) =
      before.filter test ++ child.filter test ++ after.filter test := by
  simp only [deliveries, List.filter_append]

theorem survivors_unchanged (log : List (Event V)) :
    (deliveries log).Sublist log := List.filter_sublist

def finish (s : Store V) (log : List (Event V)) (ids : List Nat)
    (accept : List (Nat × V) → Event V → Bool) : Store V :=
  if (deliveries log).all (accept (view s s.clock (changes log) ids)) then
    publish s (changes log)
  else s

theorem live_after_veto {s : Store V} {log : List (Event V)} {ids : List Nat}
    {accept : List (Nat × V) → Event V → Bool} {e : Event V}
    (mem : e ∈ deliveries log) (veto : accept (view s s.clock (changes log) ids) e = false) :
    finish s log ids accept = s := by
  unfold finish
  split
  · rename_i all
    have := List.all_eq_true.mp all e mem
    simp [veto] at this
  · rfl

theorem visible_after_acceptance {s : Store V} {log : List (Event V)} {ids : List Nat}
    {accept : List (Nat × V) → Event V → Bool} (settled : Settled s)
    (yes : ∀ e ∈ deliveries log, accept (view s s.clock (changes log) ids) e = true) :
    ids.filterMap (atTime (finish s log ids accept) (s.clock + 1)) =
      view s s.clock (changes log) ids := by
  rw [finish, ite_eq_left (List.all_eq_true.mpr yes), published_order _ _ settled]

/-- Every old reader still observes precisely the same rows,
whether the callback group accepts or refuses. -/
theorem no_premature_delivery (s : Store V) (log : List (Event V)) (ids : List Nat)
    (accept : List (Nat × V) → Event V → Bool) (fresh : Fresh s (changes log))
    (t : Nat) (past : t ≤ s.clock) :
    atTime (finish s log ids accept) t = atTime s t := by
  unfold finish
  split
  · exact funext fun i => keeps_past s _ fresh t i past
  · rfl

theorem distinct_births :
    deliveries [(3, .add false 7), (4, .add false 7), (3, .remove)] =
    [(4, .add false (7 : Nat))] := by decide

theorem child_then_retired :
    deliveries [(2, .add true 3), (2, .remove)] = ([] : List (Event Nat)) ∧
    deliveries [(2, .remove)] = ([(2, .remove)] : List (Event Nat)) := by decide

theorem double_delivery_changes_output :
    let child : List (Event Nat) := [(2, .add false 3)]
    let outer := [(1, .add false 4)] ++ child
    deliveries child ++ deliveries outer ≠ deliveries outer := by decide

end Mettapedia.Machines.Cursor.TransactionEvents
