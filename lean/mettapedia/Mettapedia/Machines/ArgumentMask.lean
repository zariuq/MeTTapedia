module

public import Mettapedia.Machines.ArgumentBasis

/-!
# A finite word for the comparison basis

The initial bits mark automatic arguments. A single pass through the
visible domain references then sets bits for earlier arguments. Missing
bits beyond a word cause extra comparisons. They cannot skip one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ArgumentBasis

variable {n : Nat} (p : Plan n)

/-- Any upper bits referring to parameters that have not yet been
supplied are immaterial. -/
def Initial (width start : Nat) :=
  ∀ i : Fin n, i.val < width → start.testBit i.val = p.automatic i

def add (width acc : Nat) (j : Fin n) : Nat :=
  if p.automatic j then acc
  else match p.source j with
  | none => acc
  | some k => if k < j.val ∧ k < width then acc ||| 2^k else acc

def word (width start : Nat) : Nat := (List.finRange n).foldl (add p width) start

def skipBit (width start : Nat) (i : Fin n) :=
  decide (i.val < width) && (word p width start).testBit i.val

def schedule (width start : Nat) :=
  (List.finRange n).filter fun i => !(skipBit p width start i)

theorem fits (width acc : Nat) (j : Fin n) (small : acc < 2 ^ width) :
    add p width acc j < 2 ^ width := by
  unfold add
  split
  · exact small
  split
  · exact small
  split
  next ok => exact Nat.or_lt_two_pow small (Nat.pow_lt_pow_right (by decide) ok.2)
  next => exact small

theorem bounded (width start : Nat) (small : start < 2 ^ width) :
    word p width start < 2 ^ width := by
  unfold word
  generalize List.finRange n = js
  induction js generalizing start with
  | nil => exact small
  | cons j js ih => exact ih _ (fits p _ _ j small)

theorem set_bit (width acc : Nat) (j i : Fin n) (low : i.val < width) :
    (add p width acc j).testBit i.val = true ↔ acc.testBit i.val = true ∨ Link p i j := by
  unfold add Link
  cases auto : p.automatic j with
  | true => simp
  | false =>
    cases h : p.source j with
    | none => simp
    | some k =>
      by_cases eq : k = i.val
      · subst k
        by_cases ord : i.val < j.val <;> simp [ord,low,Fin.lt_def,Nat.testBit_or]
      · simp only [Bool.false_eq_true,↓reduceIte]
        split <;> simp [eq,Nat.testBit_or]

theorem scan (width acc : Nat) (js : List (Fin n)) (i : Fin n) (low : i.val < width) :
    (js.foldl (add p width) acc).testBit i.val = true ↔
      acc.testBit i.val = true ∨ ∃ j ∈ js, Link p i j := by
  induction js generalizing acc with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons,ih,set_bit p width acc j i low]
    simp [or_assoc]

variable {p} {width start : Nat}

theorem run (initial : Initial p width start) (i : Fin n) :
    i ∈ schedule p width start ↔ width ≤ i.val ∨ Needed p i := by
  by_cases low : i.val < width
  · have bit := scan p width start (List.finRange n) i low
    simp only [initial i low,List.mem_finRange,true_and] at bit
    simp [schedule,skipBit,List.mem_finRange,low,word,Nat.not_le.mpr low,Needed]
    rw [Bool.eq_false_iff,ne_eq,bit,not_or,Bool.not_eq_true,not_exists]
  · simp [schedule,skipBit,List.mem_finRange,low,Nat.le_of_not_gt low]

theorem admitted (initial : Initial p width start) :
    Sufficient p (· ∈ schedule p width start) :=
  minimum.mpr fun i h => (run initial i).mpr (.inr h)

/-- The implementation attains the uniform lower bound exactly when
no omitted test lies beyond the word. The whole arity need not fit. -/
theorem optimal (initial : Initial p width start) :
    (schedule p width start).length = (basis p).card ↔
      ∀ i : Fin n, width ≤ i.val → Needed p i := by
  have dup : (schedule p width start).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup dup]
  have sub : basis p ⊆ (schedule p width start).toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr ((run initial i).mpr (.inr ((member p i).mp hi)))
  constructor
  · intro equal i high
    have same := Finset.eq_of_subset_of_card_le sub equal.le
    rw [← member,same,List.mem_toFinset,run initial]
    exact .inl high
  · intro high
    congr 1
    ext i
    rw [List.mem_toFinset,run initial,member]
    exact ⟨fun h => h.elim (high i) id,Or.inr⟩

theorem boundary :
    let p : Plan 65 := ⟨fun i => decide (63 ≤ i.val),fun _ => none⟩
    skipBit p 64 (2^63) 63 = true ∧ skipBit p 64 (2^63) 64 = false ∧
      64 ∈ schedule p 64 (2^63) ∧ ¬ Needed p 64 := by
  decide +kernel

end Mettapedia.Machines.ArgumentBasis
