module

public import Mettapedia.Machines.GuardBitmap
public import Init.Data.List.Nat.Pairwise

/-!
# Addresses from a bank of membership words

A selected position is addressed by the number of selected positions
before it. The address uses a count for every complete word and one
partial count. Neither the number of words nor the word width is fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SlotRanks

open GuardBitmap

def selected (width : Nat) (bank : Nat → Nat) (i : Nat) :=
  (bank (i / width)).testBit (i % width)

def pop (bits n : Nat) := ((List.range n).filter bits.testBit).length

def whole (width : Nat) (bank : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => whole width bank j + pop (bank j) width

def rank (width : Nat) (bank : Nat → Nat) (i : Nat) :=
  whole width bank (i / width) + pop (bank (i / width)) (i % width)

def seen (width : Nat) (bank : Nat → Nat) (n : Nat) :=
  ((List.range n).filter (selected width bank)).length

variable {width : Nat}

theorem piece (positive : 0 < width) (bank : Nat → Nat) (j r : Nat) (fits : r ≤ width) :
    seen width bank (width * j + r) = seen width bank (width * j) + pop (bank j) r := by
  unfold seen pop
  rw [List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
  congr 2
  apply List.filter_congr
  intro i hi
  have inside := Nat.lt_of_lt_of_le (List.mem_range.mp hi) fits
  simp only [Function.comp_apply,selected,Nat.add_comm (width * j),Nat.add_mul_div_left _ _ positive,
    Nat.div_eq_of_lt inside,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt inside]

theorem complete (positive : 0 < width) (bank : Nat → Nat) (j : Nat) :
    seen width bank (width * j) = whole width bank j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,piece positive _ _ _ (Nat.le_refl width),ih,whole]

theorem scan (positive : 0 < width) (bank : Nat → Nat) (i : Nat) :
    rank width bank i = seen width bank i := by
  have split := piece positive bank (i / width) (i % width) (Nat.le_of_lt (Nat.mod_lt i positive))
  rw [Nat.div_add_mod,complete positive] at split
  exact split.symm

def encode (width : Nat) (xs : List Nat) (j : Nat) := word width j xs

theorem prefix_words (width i : Nat) (xs : List Nat) (ord : xs.Pairwise (· < ·)) :
    (List.range i).filter (selected width (encode width xs)) =
      xs.filter (fun k => decide (k < i)) := by
  have l := (List.pairwise_lt_range (n := i)).filter (selected width (encode width xs))
  have r := ord.filter fun k => decide (k < i)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (Nat.lt_asymm a b).elim) l r
  apply (List.perm_ext_iff_of_nodup (l.imp fun {_ _} a => Nat.ne_of_lt a)
    (r.imp fun {_ _} a => Nat.ne_of_lt a)).mpr
  intro k
  simp only [List.mem_filter,List.mem_range,selected,encode,bit,decide_eq_true_eq,and_comm]

theorem index {xs : List Nat} (ord : xs.Pairwise (· < ·)) {i : Nat} (hi : i ∈ xs) :
    (xs.filter fun k => decide (k < i)).length = xs.idxOf i := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    obtain ⟨prior,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hi with rfl|live
    · have rest : (xs.filter fun k => decide (k < i)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro k hk
        simpa using Nat.le_of_lt (prior k hk)
      simp [rest]
    · have lt := prior i live
      simp [lt,Nat.ne_of_lt lt,ih tail live]

theorem address (positive : 0 < width) {xs : List Nat} (ord : xs.Pairwise (· < ·))
    {i : Nat} (hi : i ∈ xs) :
    rank width (encode width xs) i = xs.idxOf i := by
  rw [scan positive,seen,prefix_words _ _ _ ord,index ord hi]

theorem rounded :
    let bank := encode 64 [0,32,63,64,65,191,192]
    rank 64 bank 63 = 2 ∧ rank 64 bank 64 = 3 ∧ rank 64 bank 65 = 4 ∧
      rank 64 bank 191 = 5 ∧ rank 64 bank 192 = 6 ∧
      rank 64 bank 70 = rank 64 bank 191 ∧ selected 64 bank 70 = false := by
  decide +kernel

end Mettapedia.Machines.SlotRanks
