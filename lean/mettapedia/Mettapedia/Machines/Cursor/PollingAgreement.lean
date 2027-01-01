module

public import Mettapedia.Machines.Cursor.PollingAdequacy

/-!
# Comparing ordered selections under interruption

Two observers select occurrences from finite presentations. They can look
past different numbers of misses before seeing the same occurrence. A
comparison needs to retain at most one unmatched occurrence between them.
A poll visits one position or an end marker. The cost of the predicate
and the stability of the two presentations are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Machines.Cursor.Polling.Agreement

variable {I : Type}

inductive Pending (I : Type) where
  | left (xs ys : List I)
  | right (saved : I) (xs ys : List I)
  | last (ys : List I)

def Pending.room : Pending I → Nat
  | .left xs ys | .right _ xs ys => xs.length + ys.length + 2
  | .last ys => ys.length + 1

variable [DecidableEq I] (p q : I → Bool)

/-- Compare the two remaining observations, including an unmatched
occurrence already read on the left. -/
def answer : Pending I → Bool
  | .left xs ys => decide (xs.filter p = ys.filter q)
  | .right i xs ys => decide (i :: xs.filter p = ys.filter q)
  | .last ys => decide ([] = ys.filter q)

def compare : Pull (Pending I) Bool
  | .left [] ys => (.progress, .last ys)
  | .left (i :: xs) ys => (.progress, if p i then .right i xs ys else .left xs ys)
  | .right _ _ [] => (.item false, .last [])
  | .right i xs (j :: ys) =>
      if q j then
        if i = j then (.progress, .left xs ys) else (.item false, .last [])
      else (.progress, .right i xs ys)
  | .last [] => (.item true, .last [])
  | .last (j :: ys) =>
      if q j then (.item false, .last []) else (.progress, .last ys)

private theorem progress (s : Pending I) :
    (∃ t, compare p q s = (.progress, t) ∧ t.room + 1 = s.room ∧ answer p q t = answer p q s) ∨
    (∃ t, compare p q s = (.item (answer p q s), t) ∧ (answer p q s = true → s.room = 1)) := by
  cases s with
  | left xs ys =>
    left
    cases xs with
    | nil => exact ⟨_, rfl, by simp [Pending.room], rfl⟩
    | cons i xs =>
      refine ⟨_, rfl, ?_, ?_⟩
      · split <;> simp [Pending.room, Nat.add_right_comm]
      · cases h : p i <;> simp [answer, h]
  | right i xs ys =>
    cases ys with
    | nil => right; simp [compare, answer]
    | cons j ys =>
      by_cases good : q j = true
      · by_cases eq : i = j
        · left
          exact ⟨.left xs ys, by simp [compare, good, eq], by simp [Pending.room, Nat.add_assoc],
            by simp [answer, good, eq]⟩
        · right; simp [compare, answer, good, eq]
      · left
        exact ⟨.right i xs ys, by simp [compare, good], by simp [Pending.room, Nat.add_assoc],
          by simp [answer, good]⟩
  | last ys =>
    cases ys with
    | nil => right; simp [compare, answer, Pending.room]
    | cons j ys =>
      by_cases good : q j = true
      · right; simp [compare, answer, good]
      · left
        exact ⟨.last ys, by simp [compare, good], by simp [Pending.room],
          by simp [answer, good]⟩

/-- Each inspected row is paid for at most once. At most two additional
polls witness the ends of the streams. A disagreement can finish earlier. -/
theorem bounded (s : Pending I) :
    ∃ n t, n ≤ s.room ∧ (answer p q s = true → n = s.room) ∧
      Reads (compare p q) .first s n [answer p q s] .cut t := by
  rcases progress p q s with ⟨t, step, decreases, same⟩ | ⟨t, stop, cost⟩
  · obtain ⟨n, u, le, cost, read⟩ := bounded t
    rw [same] at read
    exact ⟨n+1, u, by omega, fun h => by rw [cost (same.trans h), decreases], .progress step read⟩
  · exact ⟨1, t, by cases s <;> simp [Pending.room], fun h => (cost h).symm, .first stop⟩
termination_by s.room
decreasing_by omega

/-- A comparison can pause just after taking a left occurrence. The
original and resumed visits have one joint allowance. -/
def returns (xs ys : List I) (first later : Nat) (value : Bool) : Prop :=
  ∃ n t, resume (provider (compare p q)) (client Bool .first) (fun _ _ => 1) later
    (start (compare p q) .first first (.left xs ys)) =
      result (compare p q) .first n [value] .cut t

theorem returns_iff (xs ys : List I) (first later : Nat)
    (fuel : xs.length + ys.length + 2 < first + later) (value : Bool) :
    returns p q xs ys first later value ↔ decide (xs.filter p = ys.filter q) = value := by
  obtain ⟨n,t,le,_,read⟩ := bounded p q (.left xs ys)
  constructor
  · rintro ⟨k,u,ok⟩
    have same := (read.unique ((resumed_iff first later).mp ok).2).2.1
    exact (List.cons.inj same).1
  · intro same
    subst value
    exact ⟨n,t,(resumed_iff first later).mpr ⟨lt_of_le_of_lt le fuel,read⟩⟩

/-- Equality requires exhausting both inputs. One further scheduler
inspection returns the decision. Insufficient fuel cannot establish it. -/
theorem confirms_iff (xs ys : List I) (first later : Nat) :
    returns p q xs ys first later true ↔
      xs.length + ys.length + 2 < first + later ∧ xs.filter p = ys.filter q := by
  constructor
  · rintro ⟨k,u,ok⟩
    obtain ⟨n,t,_,cost,read⟩ := bounded p q (.left xs ys)
    obtain ⟨bound, other⟩ := (resumed_iff first later).mp ok
    obtain ⟨rfl,same,_,_⟩ := read.unique other
    have yes := (List.cons.inj same).1
    rw [cost yes] at bound
    exact ⟨bound, of_decide_eq_true yes⟩
  · rintro ⟨fuel,eq⟩
    exact (returns_iff p q xs ys first later fuel true).mpr (decide_eq_true eq)

example : returns (· != 0) (· != 0) [1,2] [0,0,1,2] 1 8 true := by
  rw [confirms_iff]
  decide

example : ¬ returns (· != 0) (· != 0) [1,2] [0,0,1,2] 1 7 true := by
  rw [confirms_iff]
  decide

example : returns (fun _ => true) (fun _ => true) [1,2] [2,1] 1 2 false := by
  exact ⟨2,.last [],(resumed_iff 1 2).mpr ⟨by decide,.progress rfl (.first rfl)⟩⟩

#print axioms bounded
#print axioms confirms_iff

end Mettapedia.Machines.Cursor.Polling.Agreement
