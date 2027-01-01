module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

/-!
# Compiling exclusion tests into bounded integer windows

Each window is an array of words. A signed scalar selects its offset by
unsigned subtraction. The only information needed of the input range is
that the offset calculation separates the tested constants from all
other inputs. A range check precedes the single word access.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuardBitmap

def word (width j : Nat) : List Nat → Nat
  | [] => 0
  | i :: is =>
    let rest := word width j is
    if i / width = j then 2^(i % width) ||| rest else rest

theorem word_fits {width : Nat} (positive : 0 < width) (j : Nat) (is : List Nat) :
    word width j is < 2 ^ width := by
  induction is with
  | nil => exact Nat.two_pow_pos _
  | cons i is ih =>
    simp only [word]
    split
    · exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ positive)) ih
    · exact ih

theorem bit (width i : Nat) (is : List Nat) :
    (word width (i / width) is).testBit (i % width) = true ↔ i ∈ is := by
  induction is with
  | nil => simp [word]
  | cons x xs ih =>
    simp only [word,List.mem_cons]
    split
    next same =>
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
      have h := Nat.mod_add_div x width
      rw [same] at h
      have := Nat.mod_add_div i width
      constructor
      · rintro (eq|mem)
        · exact Or.inl (by omega)
        · exact Or.inr mem
      · rintro (rfl|mem)
        · exact Or.inl rfl
        · exact Or.inr mem
    next diff =>
      have ne : i ≠ x := fun eq => diff (by rw [eq])
      simp only [ih,ne,false_or]

structure Window where
  width : Nat
  span : Nat
  table : Array Nat

def pack (width span : Nat) (is : List Nat) : Window :=
  ⟨width,span,Array.ofFn fun j : Fin ((span + width - 1) / width) => word width j.val is⟩

def probe (w : Window) (i : Nat) : Bool :=
  if i < w.span then
    match w.table[i / w.width]? with
    | some row => row.testBit (i % w.width)
    | none => false
  else false

theorem address {width span i : Nat} (positive : 0 < width) (inside : i < span) :
    i / width < (span + width - 1) / width := by
  have bound : (i / width + 1) * width ≤ span + width - 1 := by
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self i width
    omega
  exact (Nat.le_div_iff_mul_le positive).mpr bound

theorem probe_iff {width : Nat} (positive : 0 < width) (span i : Nat) (is : List Nat) :
    probe (pack width span is) i ↔ i < span ∧ i ∈ is := by
  unfold pack probe
  by_cases inside : i < span
  · simp only [inside,↓reduceIte]
    have within := address positive inside
    rw [Array.getElem?_eq_getElem (by simpa using within), Array.getElem_ofFn]
    exact (bit ..).trans (by simp)
  · simp [inside]

theorem four_words {span : Nat} (short : span ≤ 256) (is : List Nat) :
    (pack 64 span is).table.size ≤ 4 := by
  simp only [pack,Array.size_ofFn]
  omega

def offset (modulus : Nat) (base x : Int) : Nat := ((x - base) % (modulus : Int)).toNat

theorem offset_separates {modulus : Nat} (pos : 0 < modulus)
    {x y : Int} (near : -(modulus : Int) < x - y ∧ x - y < modulus) (base : Int) :
    offset modulus base x = offset modulus base y ↔ x = y := by
  refine ⟨?_,fun eq => by rw [eq]⟩
  have nz : (modulus : Int) ≠ 0 := by omega
  intro eq
  have same := congrArg Int.ofNat eq
  simp only [offset,Int.ofNat_eq_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ nz)] at same
  have no := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    ((Int.emod_sub_cancel_right base).mp same)
  by_cases positive : 0 ≤ x - y
  · rw [Int.emod_eq_of_lt positive near.2] at no
    omega
  have add : (x-y + (modulus : Int)) % modulus = 0 := by rw [Int.add_emod_right,no]
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at add
  omega

def Immediate (x : Int) := -(2^62) ≤ x ∧ x < 2^62

def build (base : Int) (span : Nat) (xs : List Int) : Window :=
  pack 64 span (xs.map (offset (2^64) base))

theorem inside {base x : Int} {span : Nat} (short : span ≤ 256)
    (bounds : base ≤ x ∧ x < base + span) : offset (2^64) base x < span := by
  unfold offset
  rw [Int.emod_eq_of_lt (by omega) (by norm_num; omega)]
  omega

theorem exact_probe {base : Int} {span : Nat} {xs : List Int} {x : Int}
    (short : span ≤ 256)
    (items : ∀ y ∈ xs, Immediate y ∧ base ≤ y ∧ y < base + span) (fits : Immediate x) :
    probe (build base span xs) (offset (2^64) base x) ↔ x ∈ xs := by
  rw [build,probe_iff (by decide)]
  constructor
  · rintro ⟨_,mem⟩
    obtain ⟨y,hit,eq⟩ := List.mem_map.mp mem
    have yf := (items _ hit).1
    have same := (offset_separates (modulus := 2^64) (by decide) (x := y) (y := x)
      (by unfold Immediate at *; norm_num at *; omega) base).mp eq
    exact same ▸ hit
  · intro mem
    exact ⟨inside short (items x mem).2, List.mem_map_of_mem mem⟩

end Mettapedia.Machines.GuardBitmap
