module

public import Mettapedia.Languages.Lean.Spec.SortedParts
public import Mettapedia.Machines.SlotRanks

/-!
# The information required by a text key and by its captured row

Reading a key observes ranks only at live positions. Building the
row from the membership bits has a different obligation. It must
enumerate exactly the positions of the row in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures.Sorted

open Mettapedia.Machines.SlotRanks
open NatWeakHead OpenTerms

variable {e f : Expr} {ρ : Nat → Nat} {width : Nat}

theorem key_iff_ranks :
    parts ρ e = key e ↔ ∀ i ∈ ascending e, ρ i = position (ascending e) i := by
  constructor
  · intro h
    have readback := congrArg Parts.read h
    simp only [key,peel,ren,read_iff,Agree,Expr.bvar.injEq] at readback
    simpa only [ascending_iff] using readback
  · intro h
    have inc : Increasing (ascending e) ρ := by
      intro i a j b lt
      rw [h _ a,h _ b]
      exact ranks (ordered e) i a j b lt
    have eq : ren ρ e = code e := by
      apply (read_iff ..).mpr
      exact fun i used => congrArg Expr.bvar (h _ ((ascending_iff ..).mpr used))
    rw [same_part inc,eq,canonical]

def wordKey (width : Nat) (bank : Nat → Nat) (e : Expr) := parts (rank width bank) e

def wordRow (width : Nat) (bank : Nat → Nat) (limit : Nat) :=
  (List.range limit).filter (selected width bank)

theorem key_words (positive : 0 < width) (e : Expr) :
    wordKey width (encode width (ascending e)) e = key e :=
  key_iff_ranks.mpr fun _ live => address positive (ordered e) live

theorem words_iff (positive : 0 < width) (bank : Nat → Nat) (e : Expr) :
    wordKey width bank e = key e ↔
      ∀ i ∈ ascending e, (wordRow width bank i).length = position (ascending e) i := by
  simp only [wordKey,key_iff_ranks,scan positive,seen,wordRow]

theorem row_iff (width : Nat) (bank : Nat → Nat) (limit : Nat) (e : Expr) :
    wordRow width bank limit = ascending e ↔
      ∀ i, (i < limit ∧ selected width bank i = true) ↔ e.hasLooseBVar i = true := by
  have l := (List.pairwise_lt_range (n := limit)).filter (selected width bank)
  constructor
  · intro h i
    rw [← ascending_iff,← h,wordRow,List.mem_filter,List.mem_range]
  · intro h
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (Nat.lt_asymm a b).elim)
      l (ordered e)
    apply (List.perm_ext_iff_of_nodup (l.imp fun {_ _} a => Nat.ne_of_lt a)
      ((ordered e).imp fun {_ _} a => Nat.ne_of_lt a)).mpr
    intro i
    rw [List.mem_filter,List.mem_range,ascending_iff]
    exact h i

theorem row_words (width : Nat) (e : Expr) :
    wordRow width (encode width (ascending e)) (Expr.Extent.loose e) = ascending e := by
  apply (row_iff ..).mpr
  intro i
  rw [selected,encode,Mettapedia.Machines.GuardBitmap.bit,ascending_iff]
  exact ⟨And.right,fun used => ⟨upper _ _ used,used⟩⟩

theorem agree (positive : 0 < width) (bank : Nat → Nat) (limit : Nat)
    (correct : wordRow width bank limit = ascending e) :
    wordKey width bank e = key e := by
  apply (words_iff positive ..).mpr
  intro i live
  have bound := (((row_iff ..).mp correct i).mpr ((ascending_iff ..).mp live)).1
  have before : wordRow width bank i = wordRow width (encode width (ascending e)) i := by
    apply List.filter_congr
    intro j hj
    have inside := Nat.lt_trans (List.mem_range.mp hj) bound
    apply Bool.eq_iff_iff.mpr
    conv_rhs => rw [selected,encode,Mettapedia.Machines.GuardBitmap.bit,ascending_iff]
    rw [← (row_iff ..).mp correct j,and_iff_right inside]
  rw [before]
  exact (words_iff positive ..).mp (key_words positive e) _ live

/-- Missing the very last bit does not change any queried rank.
It does remove the last value when gathering a row. -/
theorem absent_last :
    wordKey 64 (encode 64 [0]) (.app (.bvar 0) (.bvar 65)) =
        key (.app (.bvar 0) (.bvar 65)) ∧
    wordRow 64 (encode 64 [0]) 66 ≠ ascending (.app (.bvar 0) (.bvar 65)) := by
  refine ⟨(words_iff (width := 64) (by decide) ..).mpr ?_,by decide +kernel⟩
  have exactSlots : ascending (.app (.bvar 0) (.bvar 65)) = [0,65] := by decide +kernel
  rw [exactSlots]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro i (rfl|rfl) <;> decide +kernel

end Mettapedia.Languages.Lean.Spec.Closures.Sorted
