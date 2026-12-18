module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Decoding

/-!
# Reading a number never increases its code

Every number is read as a value (`Decoder`), and the code of a value is read as that value. Reading never gives a
value whose code is larger than the number read: the codes are built from pairings and list encodings, which are
monotone, and a part read from a field is bounded by the field (`string_read_le`, `pattern_read_le`,
`bindings_read_le`, `witness_read_le`). So the witnesses read from the numbers below a bound are exactly those whose
code is below it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (witnessCode witnessListCode witnessListCode_eq)

/-! ## Monotone codes -/

theorem pair_mono {a b c d : ℕ} (first : a ≤ c) (second : b ≤ d) : Nat.pair a b ≤ Nat.pair c d := by
  calc Nat.pair a b ≤ Nat.pair c b := by
        rcases first.lt_or_eq with smaller | same
        · exact (Nat.pair_lt_pair_left b smaller).le
        · rw [same]
    _ ≤ Nat.pair c d := by
        rcases second.lt_or_eq with smaller | same
        · exact (Nat.pair_lt_pair_right c smaller).le
        · rw [same]

theorem pair_le_unpair {n a b : ℕ} (first : a ≤ n.unpair.1) (second : b ≤ n.unpair.2) : Nat.pair a b ≤ n :=
  (pair_mono first second).trans (Nat.pair_unpair n).le

theorem pair_zero_zero_le (n : ℕ) : Nat.pair 0 0 ≤ n := by
  simp [Nat.pair]

theorem encode_le : ∀ {xs ys : List ℕ}, List.Forall₂ (· ≤ ·) xs ys → Encodable.encode xs ≤ Encodable.encode ys
  | _, _, .nil => le_refl _
  | _, _, .cons head rest => by
      rw [Encodable.encode_list_cons, Encodable.encode_list_cons]
      exact Nat.succ_le_succ (pair_mono head (encode_le rest))

theorem forall₂_map_le (f : ℕ → ℕ) (le : ∀ x, f x ≤ x) : ∀ xs : List ℕ, List.Forall₂ (· ≤ ·) (xs.map f) xs
  | [] => .nil
  | x :: xs => .cons (le x) (forall₂_map_le f le xs)

/-- A list read element by element, each element's code bounded by the number read, is bounded by its code. -/
theorem encode_map_le (f : ℕ → ℕ) (le : ∀ x, f x ≤ x) (n : ℕ) :
    Encodable.encode ((Denumerable.ofNat (List ℕ) n).map f) ≤ n :=
  (encode_le (forall₂_map_le f le _)).trans (Denumerable.encode_ofNat n).le

/-! ## Names -/

theorem charValue_le (n : ℕ) : charValue n ≤ n := by
  unfold charValue
  split <;> omega

theorem string_read_le (n : ℕ) : stringCode (string.read n) ≤ n := by
  show stringCode (String.ofList ((Denumerable.ofNat (List ℕ) n).map Char.ofNat)) ≤ n
  rw [stringCode, String.toList_ofList, charListCode_eq, List.map_map]
  have same : (Char.toNat ∘ Char.ofNat) = charValue := funext toNat_ofNat
  rw [same]
  exact encode_map_le charValue charValue_le n

theorem optionString_read_le (n : ℕ) : optionStringCode (optionString.read n) ≤ n := by
  show optionStringCode (if n.unpair.1 = 1 then some (string.read n.unpair.2) else none) ≤ n
  by_cases tag : n.unpair.1 = 1
  · simp only [tag, ↓reduceIte, optionStringCode]
    exact pair_le_unpair tag.ge (string_read_le _)
  · simp only [tag, ↓reduceIte, optionStringCode]
    exact pair_zero_zero_le n

theorem strings_read_le (n : ℕ) : stringListCode (strings.read n) ≤ n := by
  rw [← code_strings, code_list]
  show Encodable.encode (((Denumerable.ofNat (List ℕ) n).map string.read).map (Coded.code : String → ℕ)) ≤ n
  rw [List.map_map]
  exact encode_map_le _ string_read_le n

theorem collType_read_le (n : ℕ) : collectionCode (collType.read n) ≤ n := by
  show collectionCode (if n = 0 then .vec else if n = 1 then .hashBag else .hashSet) ≤ n
  by_cases zero : n = 0
  · simp [zero, collectionCode]
  · by_cases one : n = 1
    · simp [one, collectionCode]
    · simp only [zero, one, ↓reduceIte, collectionCode]
      omega

/-! ## Patterns -/

theorem readPatternWithin_le : ∀ (fuel n : ℕ), patternCode (readPatternWithin fuel n) ≤ n
  | 0, n => pair_zero_zero_le n
  | fuel + 1, n => by
      have recurse := readPatternWithin_le fuel
      have listed : ∀ m, patternListCode ((Denumerable.ofNat (List ℕ) m).map (readPatternWithin fuel)) ≤ m := by
        intro m
        rw [patternListCode_eq_encode, List.map_map]
        exact encode_map_le _ recurse m
      simp only [readPatternWithin, patternNode, patternCalls]
      by_cases t0 : n.unpair.1 = 0
      · simp only [t0, ↓reduceIte]
        exact pair_le_unpair t0.ge le_rfl
      by_cases t1 : n.unpair.1 = 1
      · simp only [t1, ↓reduceIte]
        exact pair_le_unpair t1.ge (string_read_le _)
      by_cases t2 : n.unpair.1 = 2
      · simp only [t2, ↓reduceIte]
        exact pair_le_unpair t2.ge (pair_le_unpair (string_read_le _) (listed _))
      by_cases t3 : n.unpair.1 = 3
      · simp only [t3, ↓reduceIte]
        exact pair_le_unpair t3.ge (pair_le_unpair (optionString_read_le _) (recurse _))
      by_cases t4 : n.unpair.1 = 4
      · simp only [t4, ↓reduceIte]
        exact pair_le_unpair t4.ge (pair_le_unpair le_rfl (pair_le_unpair (strings_read_le _) (recurse _)))
      by_cases t5 : n.unpair.1 = 5
      · simp only [t5, ↓reduceIte]
        exact pair_le_unpair t5.ge (pair_le_unpair (recurse _) (recurse _))
      by_cases t6 : n.unpair.1 = 6
      · simp only [t6, ↓reduceIte]
        exact pair_le_unpair t6.ge (pair_le_unpair (collType_read_le _) (pair_le_unpair (listed _)
          (optionString_read_le _)))
      simp only [t0, t1, t2, t3, t4, t5, t6, ↓reduceIte]
      exact pair_zero_zero_le n

/-- **Reading a number as a pattern never increases its code.** -/
theorem pattern_read_le (n : ℕ) : patternCode (pattern.read n) ≤ n := readPatternWithin_le _ _

/-- **Reading a number as bindings never increases its code.** -/
theorem bindings_read_le (n : ℕ) : code (bindings.read n) ≤ n := by
  show code ((Denumerable.ofNat (List ℕ) n).map fun m => (string.read m.unpair.1, pattern.read m.unpair.2)) ≤ n
  rw [code_list, List.map_map]
  refine encode_map_le _ (fun m => ?_) n
  show Nat.pair (stringCode (string.read m.unpair.1)) (patternCode (pattern.read m.unpair.2)) ≤ m
  exact pair_le_unpair (string_read_le _) (pattern_read_le _)

/-! ## Witnesses -/

theorem readWitnessWithin_le : ∀ (fuel n : ℕ), witnessCode (readWitnessWithin fuel n) ≤ n
  | 0, n => pair_zero_zero_le n
  | fuel + 1, n => by
      have recurse := readWitnessWithin_le fuel
      have listed : ∀ m, witnessListCode ((Denumerable.ofNat (List ℕ) m).map (readWitnessWithin fuel)) ≤ m := by
        intro m
        rw [witnessListCode_eq, code_list, List.map_map]
        exact encode_map_le _ recurse m
      simp only [readWitnessWithin, witnessNode, witnessCalls]
      by_cases t0 : n.unpair.1 = 0
      · simp only [t0, ↓reduceIte]
        exact pair_le_unpair t0.ge (bindings_read_le _)
      by_cases t1 : n.unpair.1 = 1
      · simp only [t1, ↓reduceIte]
        exact pair_le_unpair t1.ge (pair_le_unpair (recurse _) (pair_le_unpair (pattern_read_le _)
          (pair_le_unpair (bindings_read_le _) (bindings_read_le _))))
      by_cases t2 : n.unpair.1 = 2
      · simp only [t2, ↓reduceIte]
        exact pair_le_unpair t2.ge (pair_le_unpair le_rfl (pair_le_unpair (bindings_read_le _) (listed _)))
      have t3 : 3 ≤ n.unpair.1 := by omega
      simp only [t0, t1, t2, ↓reduceIte]
      by_cases three : n.unpair.1 = 3
      · simp only [three, ↓reduceIte]
        exact pair_le_unpair t3 (listed _)
      · simp only [three, ↓reduceIte]
        exact pair_le_unpair t3 (Nat.zero_le _)

/-- **Reading a number as a witness never increases its code.** -/
theorem witness_read_le (n : ℕ) : code (witness.read n) ≤ n := readWitnessWithin_le _ _

#print axioms witness_read_le

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic
