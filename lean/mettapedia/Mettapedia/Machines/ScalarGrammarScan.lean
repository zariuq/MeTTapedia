module

public import Mettapedia.GSLT.LanguageDef.RegexClassMaterialization
public import Mettapedia.GSLT.Parsing.LanguageDefScalarUnicode
public import Mettapedia.Machines.GrammarWordFusion

/-!
# Scalar intervals for a committed grammar

The first part of the alphabet can use a direct table. The other
characters use interval membership. Separators are complemented in the
scalar universe, while a non-scalar requests ordinary execution even
if it occurs after an accepted prefix. The resulting word can be
rendered without replacing or identifying any characters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ScalarGrammarScan

open Mettapedia.GSLT.LanguageDef.RegexClassMaterialization
open Mettapedia.GSLT.LanguageDef.RegexClassInterpretation (testRanges testRanges_iff)
open Mettapedia.GSLT.Parsing.ParserProfileSemantics (isUnicodeScalar)
open Mettapedia.GSLT.Parsing.LanguageDefScalarPrinter (stringScalars stringScalars_of_valid)
open CommittedGrammarScan

def dense (bound : Nat) (ranges : Ranges) : List Bool :=
  List.ofFn fun i : Fin bound => testRanges ranges i.val

def lookup (bound : Nat) (ranges : Ranges) (point : Nat) : Option Bool :=
  if isUnicodeScalar point then
    if point < bound then (dense bound ranges)[point]? else some (testRanges ranges point)
  else none

theorem lookup_exact (bound : Nat) (ranges : Ranges) (point : Nat) :
    lookup bound ranges point =
      if isUnicodeScalar point then some (testRanges ranges point) else none := by
  by_cases small : point < bound
  · simp [lookup, small, dense]
  · simp [lookup, small]

/-- Every consuming arm commits and repeats the same category.
A single union suffices even for two tests containing the same point. -/
theorem union_exact (groups : List Ranges) (point : Nat) :
    accepts (groups.map testRanges) point = testRanges groups.flatten point := by
  induction groups with
  | nil => rfl
  | cons first later ih =>
    change (testRanges first point || accepts (later.map testRanges) point) =
      testRanges (first ++ later.flatten) point
    rw [ih]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, testRanges_iff, testRanges_iff, testRanges_iff, append_exact]

theorem classes_agree (bound : Nat) (groups : List Ranges) :
    Agrees (groups.map testRanges) (lookup bound (intersect groups.flatten universeRanges)) := by
  intro x b found
  rw [lookup_exact] at found
  split at found
  · rename_i valid
    rw [union_exact, ← Option.some.inj found]
    apply Bool.eq_iff_iff.mpr
    rw [testRanges_iff, testRanges_iff, intersect_exact, universe_exact, valid]
    simp
  · cases found

def alphabet (stops : Ranges) : Ranges := difference universeRanges stops

theorem separators_agree (bound : Nat) (stops : Ranges) :
    Agrees [fun x => !testRanges stops x] (lookup bound (alphabet stops)) := by
  intro x b found
  rw [lookup_exact] at found
  split at found
  · rename_i valid
    rw [← Option.some.inj found]
    apply Bool.eq_iff_iff.mpr
    simp [accepts, alphabet, testRanges_iff, difference_exact, universe_exact, valid,
          ← Bool.not_eq_true]
  · cases found

theorem scalar_prefix {bound : Nat} {ranges : Ranges} {xs rest : List Nat}
    (found : scan (lookup bound ranges) xs = some rest) :
    ∃ word, xs = word ++ rest ∧ ∀ x ∈ word, x.isValidChar := by
  induction xs with
  | nil =>
    simp [scan] at found
    exact ⟨[], by simp [← found], by simp⟩
  | cons x xs ih =>
    rw [scan, lookup_exact] at found
    cases valid : isUnicodeScalar x with
    | false => simp [valid] at found
    | true =>
      cases hit : testRanges ranges x with
      | false =>
        simp [valid, hit] at found
        exact ⟨[], by simp [← found], by simp⟩
      | true =>
        obtain ⟨word, initial, later⟩ := ih (by simpa [valid, hit] using found)
        refine ⟨x :: word, by simp [initial], ?_⟩
        intro y member
        rcases List.mem_cons.mp member with rfl | tail
        · simp only [isUnicodeScalar, decide_eq_true_eq] at valid
          simp only [Nat.isValidChar]
          omega
        · exact later y tail

/-- A successful read supplies the actual maximal word in scalar
positions, including when a separator has more than one byte. -/
theorem split_exact {bound : Nat} {stops : Ranges} {xs rest : List Nat}
    (found : scan (lookup bound (alphabet stops)) xs = some rest) :
    let word := xs.takeWhile (fun x => !testRanges stops x)
    stringScalars (String.ofList (word.map Char.ofNat)) = word ∧
    word ++ rest = xs ∧ rest = xs.dropWhile (fun x => !testRanges stops x) := by
  obtain ⟨_, recombine⟩ := ordered_suffix (separators_agree bound stops) found
  have split := (MaximalPrefix.read_exact (scan_reads (separators_agree bound stops) found)).2
  obtain ⟨w, head, valid⟩ := scalar_prefix found
  have same := List.append_cancel_right (recombine.trans head)
  have guard : accepts [fun x => !testRanges stops x] = (fun x => !testRanges stops x) := by
    funext x
    simp [accepts]
  rw [guard] at same recombine split
  exact ⟨stringScalars_of_valid _ (same.symm ▸ valid), recombine, split⟩

theorem word_exact {Acc Out : Type} (r : GrammarWordFusion.Reader Nat Acc Out)
    (bound limit : Nat) (stops : Ranges) (xs : List Nat) :
    let reader := {r with guards := [fun x => !testRanges stops x]}
    GrammarWordFusion.run reader (lookup bound (alphabet stops)) limit xs =
      GrammarWordFusion.source reader xs :=
  GrammarWordFusion.fusion (separators_agree bound stops) limit xs

theorem scan_classes (bound : Nat) (groups : List Ranges) (xs : List Nat) :
    run (lookup bound (intersect groups.flatten universeRanges)) (groups.map testRanges) xs =
      search (rules (groups.map testRanges)) xs :=
  fallback (classes_agree bound groups) xs

theorem four_byte_word :
    scan (lookup 8 (alphabet [(955,955)])) [128075,956,955,955] = some [955,955] := by decide

theorem bad_scalar :
    scan (lookup 8 (alphabet [(32,32)])) [97,55296,32] = none := by decide

theorem unchecked_complement :
    (!testRanges [(32,32)] 55296) = true ∧ testRanges (alphabet [(32,32)]) 55296 = false := by
  decide

theorem shared_prefix :
    scan (lookup 8 (alphabet [(955,955)])) [954,956,955] = some [955] := by decide

end Mettapedia.Machines.ScalarGrammarScan
