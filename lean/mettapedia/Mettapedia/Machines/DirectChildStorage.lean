module

public import Mettapedia.Machines.PackedAnswerImages
public import Lean.Elab.Tactic.Omega

/-!
# Building a private child vector during graph transport

A parent waiting for its children has an unpublished vector. Each
successful child lookup initializes one more slot. Only after the last
slot is initialized does the finished node enter the forwarding table.
A failed lookup cannot be satisfied by its own pending parent.

The comparison is with gathering all children, then copying that
sequence into the parent. Storage counts the destination words of
ordinary expression records, including intermediate arrays retained
by an arena. It excludes traversal stacks and the forwarding index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DirectChildStorage

open PackedAnswerImages

variable {V : Type}

/-- The public store and the private vector have disjoint addresses. -/
def fill (s : Store V) : Nat → Store V → Record V → Option (Store V)
  | _, draft, [] => some draft
  | i, draft, x :: xs => do
    let value ← read s x
    fill s (i+1) (Function.update draft i (some value)) xs

def inspect (d : Store V) : Nat → Nat → Option (List V)
  | _, 0 => some []
  | i, n + 1 => do
    let x ← d i
    let xs ← inspect d (i+1) n
    return x :: xs

theorem earlier_slots (s d d' : Store V) (fields : Record V) {j i : Nat}
    (lt : j < i) (ok : fill s i d fields = some d') : d' j = d j := by
  induction fields generalizing i d with
  | nil => simp [fill] at ok; rw [ok]
  | cons x xs ih =>
    cases h : read s x with
    | none => simp [fill,h] at ok
    | some a =>
      have next : fill s (i+1) (Function.update d i (some a)) xs = some d' := by
        simpa [fill,h] using ok
      rw [ih _ (Nat.lt_succ_of_lt lt) next, Function.update_of_ne (Nat.ne_of_lt lt)]

theorem ordered_children (s d : Store V) (i : Nat) (fields : Record V) :
    (fill s i d fields).bind (fun built => inspect built i fields.length) =
      fields.mapM (read s) := by
  induction fields generalizing i d with
  | nil => rfl
  | cons x xs ih =>
    cases h : read s x with
    | none => simp [fill, List.mapM_cons, h]
    | some a =>
      let next := Function.update d i (some a)
      have rest := ih next (i+1)
      cases h' : fill s (i+1) next xs with
      | none =>
        rw [List.mapM_cons, ← rest]
        simp [fill, h, h', next] at *
      | some built =>
        have first : built i = some a := by
          rw [earlier_slots s next built xs (Nat.lt_succ_self i) h']
          simp [next]
        rw [List.mapM_cons, ← rest]
        simp only [fill, h, List.length_cons]
        change (fill s (i+1) next xs).bind _ = _
        rw [h']
        simp [inspect, first]

def direct (build : List V → V) (root : PackedAnswerImages.Field V) :
    Store V → List (Nat × Record V) → Option V
  | s, [] => read s root
  | s, (i, fields) :: rest => do
    let values ← (fill s 0 (fun _ => none) fields).bind
      (fun built => inspect built 0 fields.length)
    direct build root (Function.update s i (some (build values))) rest

theorem direct_exact (build : List V → V) (root : PackedAnswerImages.Field V)
    (s : Store V) (rs : List (Nat × Record V)) :
    direct build root s rs = run build root s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons pair rs ih =>
    obtain ⟨i, fields⟩ := pair
    rw [direct, run, ordered_children]
    cases h : fields.mapM (read s) with
    | none => rfl
    | some values => exact ih _

theorem direct_relabel {f : Nat → Nat} (inj : Function.Injective f)
    (build : List V → V) (root : PackedAnswerImages.Field V) {a b : Store V} (same : Corresponds f a b)
    (records : List (Nat × Record V)) :
    direct build (relabel f root) b (records.map (relocate f)) =
      run build root a records := by
  rw [direct_exact, run_relabel inj build root same]

def words (header copies : Nat) (records : List (Nat × Record V)) : Nat :=
  (records.map fun r => header + copies * r.2.length).sum

theorem saved (header : Nat) (rs : List (Nat × Record V)) :
    words header 2 rs = words header 1 rs + (rs.map fun r => r.2.length).sum := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [words, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem repeated_reference :
    direct List.sum (.link 1) (fun _ => none)
      [(0, [.literal 5]), (1, [.link 0, .link 0])] = some (10 : Nat) := by
  decide

theorem early_publication_changes_failure :
    let rs : List (Nat × Record Nat) := [(0, [.literal 1, .link 0])]
    direct List.sum (.link 0) (fun _ => none) rs = none ∧
    direct List.sum (.link 0) (Function.update (fun _ => none) 0 (some 0)) rs = some 1 := by
  decide

end Mettapedia.Machines.DirectChildStorage
