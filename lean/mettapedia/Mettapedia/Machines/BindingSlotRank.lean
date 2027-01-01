module

public import Mettapedia.Machines.SlotRanks

/-!
# Numbering a single binder occurrence from a support word

A field of an operator can introduce several binders. Numbering the
outer live variables densely leaves the first positions for the local
binders. The number of the resulting slot is an integer. It is not
necessarily the index of a bit of the original support word.

Only the part of the context observed by the term is required. In
particular, no constraint on the numbering of unused positions is
imposed. A rank taken at an absent bit cannot certify a variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BindingSlot

open SlotRanks

/-- The mask below position `i` is applied before counting. -/
def below (width live i : Nat) : Nat := pop (live &&& (2 ^ i - 1)) width

theorem below_eq {width i : Nat} (fits : i ≤ width) (live : Nat) :
    below width live i = pop live i := by
  have initial : (List.range width).filter (fun j => decide (j < i)) = List.range i := by
    conv => lhs; rw [← Nat.add_sub_of_le fits, List.range_add]
    rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
    · simp
    · intro j member
      rcases List.mem_map.mp member with ⟨k, _, rfl⟩
      simp
    · intro j member
      exact decide_eq_true (List.mem_range.mp member)
  unfold below pop
  conv => rhs; rw [← initial, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro j _
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one]

/-- At the enclosing node, `live` stores the support relative to that
node. Bound indices stay fixed. Only outer indices are compressed. -/
def slot (width live depth i : Nat) : Nat :=
  if i < depth then i else depth + below width live (i - depth)

/-- Concrete positions that the support permits at this field. -/
def Occurs (xs : List Nat) (depth i : Nat) := i < depth ∨ i - depth ∈ xs

def names (xs : List Nat) (depth i : Nat) : Nat :=
  if i < depth then i else depth + xs.idxOf (i - depth)

/-- A support may be sparse, but every mentioned outer position has a
bit in this word. No assumption on the number of binders is needed. -/
def Fits (width : Nat) (xs : List Nat) := ∀ j ∈ xs, j < width

variable {xs : List Nat} {depth i j width : Nat}

theorem address (order : xs.Pairwise (· < ·)) (fits : Fits width xs)
    (live : Occurs xs depth i) :
    slot width (encode width xs 0) depth i = names xs depth i := by
  unfold slot names
  by_cases bound : i < depth
  · rw [ite_eq_left bound, ite_eq_left bound]
  rw [ite_eq_right bound, ite_eq_right bound]
  have atSlot := live.resolve_left bound
  have inside := fits _ atSlot
  have rankEq := SlotRanks.address (Nat.zero_lt_of_lt inside) order atSlot
  rw [rank, Nat.div_eq_of_lt inside, Nat.mod_eq_of_lt inside, whole, Nat.zero_add] at rankEq
  rw [below_eq (Nat.le_of_lt inside), rankEq]

theorem names_inj (a : Occurs xs depth i) :
    names xs depth i = names xs depth j ↔ i = j := by
  refine ⟨fun eq => ?_, fun h => h ▸ rfl⟩
  unfold names at eq
  split at eq <;> split at eq
  · exact eq
  · omega
  · omega
  · next hi hj =>
      have same := (List.idxOf_inj (a.resolve_left hi)).mp (Nat.add_left_cancel eq)
      omega

theorem slot_inj (order : xs.Pairwise (· < ·)) (fits : Fits width xs)
    (a : Occurs xs depth i) (b : Occurs xs depth j) :
    slot width (encode width xs 0) depth i =
      slot width (encode width xs 0) depth j ↔ i = j := by
  rw [address order fits a, address order fits b, names_inj a]

/-- Exact image of the address map. This is also the least number of
positions sufficient for all possible variable children of the field. -/
theorem range_iff (order : xs.Pairwise (· < ·)) (fits : Fits width xs) :
    (∃ i, Occurs xs depth i ∧ slot width (encode width xs 0) depth i = j) ↔
      j < depth + xs.length := by
  constructor
  · rintro ⟨i, member, rfl⟩
    rw [address order fits member, names]
    split
    · omega
    · next h =>
      have strict := List.idxOf_lt_length_of_mem (member.resolve_left h)
      omega
  · intro inside
    by_cases bound : j < depth
    · have here : Occurs xs depth j := Or.inl bound
      exact ⟨j, here, by rw [address order fits here, names, ite_eq_left bound]⟩
    have h : j - depth < xs.length := by omega
    let x := xs[j - depth]
    have used : Occurs xs depth (depth + x) :=
      Or.inr (by simpa only [Nat.add_sub_cancel_left] using List.getElem_mem h)
    refine ⟨depth + x, used, ?_⟩
    rw [address order fits used, names, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have noDup := order.imp fun {_ _} a => Nat.ne_of_lt a
    rw [show xs.idxOf x = j - depth from List.Nodup.idxOf_getElem noDup _ h]
    omega

/-- The rank cannot exceed the position counted. A child already
confined to a word can therefore still be carried by a word. -/
theorem only_down (depth width live i : Nat) : slot width live depth i ≤ i := by
  unfold slot
  split
  · exact Nat.le_refl _
  · next outer =>
    by_cases inside : i - depth ≤ width
    · rw [below_eq inside]
      have h : pop live (i - depth) ≤ i - depth := by
        simpa only [pop, List.length_range] using
          (List.filter_sublist (p := live.testBit) (l := List.range (i - depth))).length_le
      omega
    · have h : below width live (i - depth) ≤ width := by
        simpa only [below, pop, List.length_range] using
          (List.filter_sublist (p := (live &&& (2 ^ (i - depth) - 1)).testBit)
            (l := List.range width)).length_le
      omega

end Mettapedia.Machines.BindingSlot
