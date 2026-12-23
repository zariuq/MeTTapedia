module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
public import Mettapedia.GSLT.Compilation.Correctness.ModuleConstruction
public import Mettapedia.Tools.KernelReflexivity
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
meta import Lean.Elab.BuiltinNotation
-- Kernel reduction of the grammar lexer uses the list splitting equations.
import all Init.Data.List.SplitOn.Basic
-- The rewrite of `quotedLiteral` unfolds the string search and the slices it folds over.
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Basic

/-!
# The grammar's literals in the kernel

An authored stage records a parse certificate checked by the reader of module files, built from
the grammar `ModuleGrammar.Notation.source` by `readFormat`. The reader computes the value of
every quoted literal of the grammar with `quotedLiteral`, which unescapes with `String.replace`.
The kernel cannot unfold that replacement: its loop decides the well-foundedness of its measure
classically.

* `replace_unescape`: for every string, replacing `\\` by `\` is the unescape of its characters,
  read from core's model of the string searcher.
* `quotedLiteral_eq`: hence `quotedLiteral` is `quotedLiteralK`, which unescapes the list of
  characters.
* `literals`: with that equation, the kernel reads the reader's grammar with `readFormat` and
  computes its table of 78 literals. No definition of the reader is changed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Literals

open String.Slice.Pattern String.Slice.Pattern.Model
open Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
open Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation

/-- Replace each pair of backslashes by one backslash, left to right. -/
def unescape : List Char → List Char
  | '\\' :: '\\' :: rest => '\\' :: unescape rest
  | c :: rest => c :: unescape rest
  | [] => []

theorem unescape_single (c : Char) (rest : List Char)
    (h : ¬ (c = '\\' ∧ rest.head? = some '\\')) :
    unescape (c :: rest) = c :: unescape rest :=
  unescape.eq_2 c rest fun _ hc hr => h ⟨hc, by simp [hr]⟩

/-- A prefix in which no backslash is followed by a backslash is kept as it is. -/
theorem unescape_append (xs ys : List Char)
    (h : ∀ u c w, xs = u ++ c :: w → ¬ (c = '\\' ∧ (w ++ ys).head? = some '\\')) :
    unescape (xs ++ ys) = xs ++ unescape ys := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [List.cons_append, unescape_single c (xs ++ ys) (h [] c xs rfl),
      ih fun u d w e => h (c :: u) d w (by rw [e]; rfl)]
    rfl

theorem pair_toList : ("\\\\" : String).toList = ['\\', '\\'] := by decide

theorem single_toList : ("\\" : String).toList = ['\\'] := by decide

/-- **The fold over a valid search unescapes the rest of the slice.** A function that appends
`\` at each match and the matched text at each rejection, folded over the steps of a valid search
for `\\`, appends the unescape of the characters from the search's start. -/
theorem fold_unescape {s : String.Slice} (f : String → SearchStep s → String)
    (hm : ∀ acc a b, (f acc (.matched a b)).toList = acc.toList ++ ['\\'])
    (hr : ∀ acc (a b : s.Pos) (h : a ≤ b),
      (f acc (.rejected a b)).toList = acc.toList ++ (s.slice a b h).copy.toList)
    {p : s.Pos} {l : List (SearchStep s)} (valid : IsValidSearchFrom ("\\\\" : String) p l)
    (acc : String) :
    (l.foldl f acc).toList = acc.toList ++ unescape (s.sliceFrom p).copy.toList := by
  induction valid generalizing acc with
  | endPos => simp [String.Slice.copy_sliceFrom_endPos, unescape]
  | matched found _ ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨t₁, t₂, before, after⟩ := ForwardSliceSearcher.isLongestMatchAt_iff_splits.mp
      (ForwardStringSearcher.isLongestMatchAt_iff_isLongestMatchAt_toSlice.mp found)
    rw [before.copy_sliceFrom_eq, after.copy_sliceFrom_eq, hm, String.toList_append,
      String.copy_toSlice, pair_toList]
    simp [unescape]
  | @mismatched rest startPos endPos lt none _ ih =>
    rw [List.foldl_cons, ih, hr _ _ _ (Std.le_of_lt lt)]
    obtain ⟨t₁, t₂, before, after⟩ :=
      String.Slice.copy_slice_eq_iff_splits.mp ⟨Std.le_of_lt lt, rfl⟩
    generalize (s.slice startPos endPos (Std.le_of_lt lt)).copy = m at before after ⊢
    rw [before.copy_sliceFrom_eq, after.copy_sliceFrom_eq, String.toList_append,
      unescape_append, List.append_assoc]
    intro u c w split ⟨backslash, next⟩
    subst backslash
    obtain ⟨v, hv⟩ : ∃ v, w ++ t₂.toList = '\\' :: v := by
      cases e : w ++ t₂.toList with
      | nil => simp [e] at next
      | cons d v =>
        simp only [e, List.head?_cons, Option.some.injEq] at next
        exact ⟨v, by rw [next]⟩
    have whole : s.copy = (t₁ ++ String.ofList u) ++ ("\\\\" ++ String.ofList v) := by
      rw [before.eq_append]
      apply String.toList_injective
      simp only [String.toList_append, String.toList_ofList, pair_toList, split]
      simp [hv]
    have at_pos := String.Slice.Pos.splits_ofEqAppend whole
    refine none _ ((before.le_iff_exists_eq_append at_pos).mpr ⟨String.ofList u, rfl, ?_⟩)
      ((at_pos.lt_iff_exists_eq_append after).mpr ⟨String.ofList ('\\' :: w), ?_, ?_, ?_⟩)
      (ForwardStringSearcher.matchesAt_iff_toSlice.mpr
        (ForwardSliceSearcher.matchesAt_iff_splits.mpr ⟨_, String.ofList v, by
          rw [String.copy_toSlice]; exact at_pos⟩))
    · apply String.toList_injective
      simp only [String.toList_append, String.toList_ofList, pair_toList, split]
      simp [hv]
    · intro e
      have := congrArg String.toList e
      simp at this
    · apply String.toList_injective
      simp [String.toList_append, String.toList_ofList, split]
    · apply String.toList_injective
      simp only [String.toList_append, String.toList_ofList, pair_toList]
      simp [hv]

/-- **Replacing `\\` by `\` unescapes the characters**, for every string. -/
theorem replace_unescape (t : String) :
    t.replace "\\\\" "\\" = String.ofList (unescape t.toList) := by
  apply String.toList_injective
  rw [String.replace, String.Slice.replace, ← Std.Iter.foldl_toList, String.toList_ofList,
    fold_unescape _ ?matched ?rejected
      ((ForwardStringSearcher.lawfulToForwardSearcherModel (pat := "\\\\")
        (by decide)).isValidSearchFrom_toList t.toSlice) ""]
  · simp [String.copy_toSlice]
  case matched =>
    intro acc a b
    change (acc ++ ("\\" : String).toSlice.copy).toList = _
    rw [String.copy_toSlice, String.toList_append, single_toList]
  case rejected =>
    intro acc a b h
    change (acc ++ (t.toSlice.slice! a b).copy).toList = _
    rw [String.Slice.slice!, dite_eq_left h, String.toList_append]

/-- The value of a quoted literal, read on its list of characters. -/
def quotedLiteralK (word : String) : Option String := do
  let chars := word.toList
  guard (chars.length ≥ 2 && chars.head? == some '"' && chars.getLast? == some '"')
  return String.ofList (unescape (chars.drop 1).dropLast)

/-- **The reader's literal values, read on characters.** -/
theorem quotedLiteral_eq : quotedLiteral = quotedLiteralK := by
  funext word
  simp only [quotedLiteral, quotedLiteralK, replace_unescape, String.Slice.toString,
    String.Slice.toList_copy_dropEnd, String.toList_copy_drop, List.dropLast_eq_take,
    List.length_drop]

section
set_option maxRecDepth 85000

/-- The characters of the grammar, proposed by the elaborator; `spelling` checks them. -/
noncomputable def characters : List Char := by_elab return Lean.toExpr source.toList

theorem spelling : String.ofList characters = source := by kernel_reflexivity

/-- The literals of the module grammar, in the order `Format.literals` lists them. -/
def table : List String :=
  ["Module", "{", "}", ":", "*", ";", "(", ")", ",", "@", ".", "_", "■", "import", "as", "Theory",
   "theory", "let", "=", "in", "\\/", "Types", "Exports", "Terms", "Replacements", "Equations",
   "Rewrites", "Inductives", "Judgments", "Inferences", "Formation", "parameters", "indices", "->",
   "[", "]", "=>", "|-", "![", "wrapped", "rewrite", "fold", "oracle", "::=", "comment", "token",
   "separator", "terminator", "coercions", "layout", "stop", "toplevel", "nonempty", "|", "-", "+",
   "?", "^", ".*sep", "sep", ".*delim", "==", "if", "then", "~>", "≡", "≈", "∈", "/=", "~>*", "#",
   "scopedStep", "scopedPath", "forAll", "subst", "...", "#{", "/"]

/-- **The kernel reads the grammar's literal table.** `readFormat` on the reader's own grammar,
with every literal valued by `quotedLiteral`, lists these 78 literals. The kernel evaluates it
after `quotedLiteral` is rewritten by `quotedLiteral_eq`. -/
theorem literals : (readFormat source).map Format.literals = some table := by
  rw [← spelling, readFormat, String.toList_ofList]
  unfold production part
  rw [quotedLiteral_eq]
  kernel_reflexivity

end

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Literals
