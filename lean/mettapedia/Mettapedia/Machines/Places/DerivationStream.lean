module

public import Mettapedia.Machines.Places.DerivationWords

/-!
# A sparse ordered stream of discharged groups

At group j, each premise contributes some bits to j and some to j-1.
There is just one group to remember between input keys. Consecutive
keys contribute to a common group, a gap permits two separate writes,
and the lower half of group zero falls out of the context.

The input enumerates any superset of the occupied keys in increasing
order. It can be obtained by merging the occupied keys of the premises.
No contiguity assumption or traversal of empty positions is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.DerivationWords.Stream

abbrev Row := Nat × Word
abbrev Pairs := Nat → BitVec 64

def highAt (f : Pairs) (j : Nat) : Word := (f j).extractLsb' 32 32
def lowAt (f : Pairs) (j : Nat) : Word := (f j).extractLsb' 0 32

def emit (j : Nat) (w : Word) : List Row :=
  if w = 0 then [] else [(j,w)]

def finish (f : Pairs) : Option Nat → List Row
  | none => []
  | some p => emit p (highAt f p)

def carry (f : Pairs) : Nat → List Row
  | 0 => []
  | j + 1 => emit j (lowAt f (j+1))

def before (f : Pairs) (pending : Option Nat) (j : Nat) : List Row :=
  match pending with
  | some p =>
    if j = p + 1 then emit p (highAt f p ||| lowAt f j)
    else finish f (some p) ++ carry f j
  | none => carry f j

def produce (f : Pairs) (pending : Option Nat) : List Nat → List Row
  | [] => finish f pending
  | j :: js => before f pending j ++ produce f (some j) js

def Has (rs : List Row) (j i : Nat) : Prop :=
  ∃ r ∈ rs, r.1 = j ∧ r.2.getLsbD i

theorem has_emit (k j i : Nat) (w : Word) :
    Has (emit k w) j i ↔ k = j ∧ w.getLsbD i := by
  unfold emit
  split
  next h => subst w; simp [Has]
  · simp [Has]

theorem has_append (xs ys : List Row) (j i : Nat) :
    Has (xs ++ ys) j i ↔ Has xs j i ∨ Has ys j i := by
  simp only [Has, List.mem_append]
  grind

theorem has_carry (f : Pairs) (k j i : Nat) :
    Has (carry f k) j i ↔ k = j+1 ∧ (lowAt f k).getLsbD i := by
  cases k with
  | zero => simp [carry, Has]
  | succ k => simp [carry, has_emit]

theorem has_before (f : Pairs) (p : Option Nat) (k j i : Nat) :
    Has (before f p k) j i ↔ Has (finish f p) j i ∨
      k = j+1 ∧ (lowAt f k).getLsbD i := by
  cases p with
  | none => rw [before, has_carry]; simp [finish, Has]
  | some a =>
    by_cases next : k = a+1
    · simp only [before, ite_eq_left next, finish, has_emit, BitVec.getLsbD_or, Bool.or_eq_true]
      grind
    · rw [before, ite_eq_right next, has_append, has_carry]

theorem has_produce (f : Pairs) (p : Option Nat) (js : List Nat) (j i : Nat) :
    Has (produce f p js) j i ↔ Has (finish f p) j i ∨
      j ∈ js ∧ (highAt f j).getLsbD i ∨ j+1 ∈ js ∧ (lowAt f (j+1)).getLsbD i := by
  induction js generalizing p with
  | nil => simp [produce]
  | cons k ks ih =>
    rw [produce, has_append, has_before, ih, finish, has_emit]
    simp only [List.mem_cons]
    grind

def Covers (f : Pairs) (js : List Nat) := ∀ j, f j ≠ 0 → j ∈ js

/-- At each output coordinate the only possible contributors are the
high half at that coordinate and the low half one step ahead. -/
theorem exact (f : Pairs) (js : List Nat) (all : Covers f js) (j i : Nat) :
    Has (produce f none js) j i ↔
      (highAt f j).getLsbD i ∨ (lowAt f (j+1)).getLsbD i := by
  rw [has_produce]
  have no : ¬ Has (finish f none) j i := by simp [Has, finish]
  rw [or_iff_right no]
  constructor
  · exact Or.imp And.right And.right
  · rintro (top | bottom)
    · exact .inl ⟨all j (by intro h; simp [highAt, h] at top),top⟩
    · exact .inr ⟨all (j+1) (by intro h; simp [lowAt, h] at bottom),bottom⟩

/-- Streamed blocks are suitable for a forward-only read cursor. -/
def Ordered (rs : List Row) : Prop :=
  rs.Pairwise (fun a b => a.1 < b.1) ∧ ∀ r ∈ rs, r.2 ≠ 0

theorem ordered_nil : Ordered [] := by simp [Ordered]

theorem ordered_emit (j : Nat) (w : Word) : Ordered (emit j w) := by
  unfold emit
  split
  · exact ordered_nil
  next h => exact ⟨by simp, by simpa only [List.mem_singleton, forall_eq] using h⟩

theorem key_of_emit {r : Row} {j : Nat} {w : Word} (h : r ∈ emit j w) :
    r.1 = j := by
  unfold emit at h
  split at h
  · contradiction
  · obtain rfl := List.mem_singleton.mp h
    rfl

theorem Ordered.append {xs ys : List Row} (a : Ordered xs) (b : Ordered ys)
    (lt : ∀ x ∈ xs, ∀ y ∈ ys, x.1 < y.1) : Ordered (xs ++ ys) := by
  refine ⟨List.pairwise_append.mpr ⟨a.1,b.1,lt⟩, ?_⟩
  intro r h
  exact (List.mem_append.mp h).elim (a.2 r) (b.2 r)

theorem ordered_finish (f : Pairs) (p : Option Nat) : Ordered (finish f p) := by
  cases p with
  | none => exact ordered_nil
  | some k => exact ordered_emit _ _

theorem ordered_carry (f : Pairs) (j : Nat) : Ordered (carry f j) := by
  cases j with
  | zero => exact ordered_nil
  | succ j => exact ordered_emit _ _

theorem ordered_before (f : Pairs) (p : Option Nat) (j : Nat)
    (early : ∀ a ∈ p, a < j) : Ordered (before f p j) := by
  cases p with
  | none => exact ordered_carry _ _
  | some a =>
    have lt := early a rfl
    rw [before]
    split
    · exact ordered_emit _ _
    · apply (ordered_finish _ _).append (ordered_carry _ _)
      intro x hx y hy
      cases j with
      | zero => omega
      | succ j =>
        rw [key_of_emit (show x ∈ emit a (highAt f a) from hx),
            key_of_emit (show y ∈ emit j (lowAt f (j+1)) from hy)]
        omega

theorem bounds_before (f : Pairs) (p : Option Nat) (j : Nat)
    (early : ∀ a ∈ p, a < j) (r : Row) (h : r ∈ before f p j) :
    r.1 < j ∧ ∀ a ∈ p, a ≤ r.1 := by
  have carry_bound (q : r ∈ carry f j) : r.1+1 = j := by
    cases j with
    | zero => contradiction
    | succ j =>
      rw [key_of_emit (show r ∈ emit j (lowAt f (j+1)) from q)]
  cases p with
  | none =>
    have := carry_bound h
    exact ⟨by omega,by simp⟩
  | some a =>
    have lt := early a rfl
    have le : r.1 = a ∨ r.1+1 = j := by
      rw [before] at h
      split at h
      · exact .inl (key_of_emit h)
      · rcases List.mem_append.mp h with l | right
        · exact .inl (key_of_emit (show _ ∈ emit a (highAt f a) from l))
        · exact .inr (carry_bound right)
    exact ⟨by omega, by simpa using (show a ≤ r.1 by omega)⟩

theorem ordered (f : Pairs) (js : List Nat) (inc : js.Pairwise (· < ·))
    (p : Option Nat) (early : ∀ a ∈ p, ∀ j ∈ js, a < j) :
    Ordered (produce f p js) ∧ ∀ r ∈ produce f p js, ∀ a ∈ p, a ≤ r.1 := by
  induction js generalizing p with
  | nil =>
    refine ⟨ordered_finish _ _, ?_⟩
    cases p with
    | none => simp
    | some a =>
      intro r h b hb
      obtain rfl : a = b := Option.some.inj hb
      rw [key_of_emit (show r ∈ emit a (highAt f a) from h)]
  | cons j js ih =>
    obtain ⟨lt, rest⟩ := List.pairwise_cons.mp inc
    have earlier : ∀ a ∈ p, a < j := fun a pa => early a pa _ (by simp)
    obtain ⟨later, low⟩ := ih rest (some j) (by simpa using lt)
    have bound := bounds_before f p j earlier
    rw [produce]
    refine ⟨(ordered_before f p j earlier).append later ?_, ?_⟩
    · exact fun x hx y hy => Nat.lt_of_lt_of_le (bound x hx).1 (low y hy j rfl)
    · intro r hr a ha
      rcases List.mem_append.mp hr with l | right
      · exact (bound _ l).2 a ha
      · exact Nat.le_trans (Nat.le_of_lt (earlier _ ha)) (low _ right j rfl)

theorem canonical (f : Pairs) (js : List Nat) (inc : js.Pairwise (· < ·)) :
    Ordered (produce f none js) :=
  (ordered f js inc none (by simp)).1

end Mettapedia.Machines.Places.DerivationWords.Stream
