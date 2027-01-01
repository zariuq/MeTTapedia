module

public import Mettapedia.Machines.PreparedQuery

/-!
# Ordering and multiplicity for a single space question

An index can enumerate in its own order. A singleton answers a
request for the first binding without reading the space again.
Only an ambiguity needs an ordered first search. An existence
request is allowed to stop on the first hit in either order.

A deferred comparison is never passed to the no-answer branch.
A failure to read the index can use another reader, for which the
same hypotheses must hold on the same logical space.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

inductive Demand where
  | one
  | first
  | any
  deriving DecidableEq

def Demand.early : Demand → Bool
  | .any => true
  | .first | .one => false

variable {Row A : Type} {q : Demand} {xs ys : List A} {answer : Option A}

def Meaning (q : Demand) (xs : List A) (answer : Option A) : Prop :=
  match q with
  | .one => xs = answer.toList
  | .first => xs.head? = answer
  | .any => xs.isEmpty = answer.isNone

/-- Two distinct empty outcomes. The outer option reports whether
the reader is able to answer. The inner option selects an arm. -/
def take : Option (Bucket A) → Option (Option A)
  | some .empty => some none
  | some (.one x) => some (some x)
  | _ => none

def select (q : Demand) (result : Option (Bucket A))
    (ordered : Unit → Option (Bucket A)) : Option (Option A) :=
  match result with
  | some .several => if q = .first then take (ordered ()) else none
  | v => take v

theorem take_unique (h : take (some (summarize false xs)) = some answer) :
    xs = answer.toList := by
  match xs with
  | [] | [_] => cases h; rfl
  | _ :: _ :: _ => contradiction

theorem take_first (h : take (some (summarize true xs)) = some answer) :
    xs.head? = answer := by
  cases xs <;> cases h <;> rfl

theorem any_order (same : ys.Perm xs)
    (h : take (some (summarize true ys)) = some answer) :
    xs.isEmpty = answer.isNone := by
  have length := same.length_eq
  have right := take_first h
  subst answer
  cases xs <;> cases ys <;> first | rfl | simp at length

theorem unique_order (same : ys.Perm xs)
    (h : take (some (summarize false ys)) = some answer) :
    xs = answer.toList := by
  rw [order_free same] at h
  exact take_unique h

theorem select_sound {index : Option (Bucket A)} {ordered : Unit → Option (Bucket A)}
    (same : ys.Perm xs)
    (fast : ∀ a, index = some a → summarize q.early ys = a)
    (slow : ∀ a, ordered () = some a → summarize true xs = a)
    (found : select q index ordered = some answer) : Meaning q xs answer := by
  cases index with
  | none => contradiction
  | some a =>
    have shape := fast a rfl
    cases q with
    | one =>
      change xs = answer.toList
      apply unique_order same
      change summarize false ys = a at shape
      rw [shape]
      cases a <;> exact found
    | any =>
      change xs.isEmpty = answer.isNone
      apply any_order same
      change summarize true ys = a at shape
      rw [shape]
      cases a <;> exact found
    | first =>
      change xs.head? = answer
      cases a with
      | several =>
        apply take_first
        have chosen : take (ordered ()) = some answer := found
        cases seen : ordered () with
        | none => rw [seen] at chosen; contradiction
        | some a =>
          rw [slow a seen]
          rwa [seen] at chosen
      | empty | one =>
        have only : xs = answer.toList := by
          apply unique_order same
          change summarize false ys = _ at shape
          rw [shape]
          exact found
        rw [only]
        cases answer <;> rfl

def ask (q : Demand) (cheap direct : Row → Fit A) (index order : List Row) :=
  select q (scan cheap q.early index) (fun _ => scan direct true order)

theorem ask_sound {cheap direct : Row → Fit A} {index order : List Row} {hits : Row → List A}
    (indexed : ∀ i ∈ index, Represents (cheap i) (hits i))
    (ordered : ∀ i ∈ order, Represents (direct i) (hits i))
    (same : (index.flatMap hits).Perm (order.flatMap hits))
    (found : ask q cheap direct index order = some answer) :
    Meaning q (order.flatMap hits) answer :=
  select_sound same (fun _ h => scan_sound indexed h) (fun _ h => scan_sound ordered h) found

end Mettapedia.Machines.PreparedQuery
