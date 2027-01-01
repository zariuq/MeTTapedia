module

public import Mettapedia.GSLT.Compilation.BottomUp.ColumnDischarge

/-!
# Shared-column examples and separation tests

The input, the fixed list pattern and the open list pattern use the
same representation as PeTTa. The continuation can inspect both the
selected body and the matched variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Columns.PeTTa.Controls

open Mettapedia.GSLT.LanguageDef.OrderedPatternMatrixCompilation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (Equation)

def cell (first rest : Atom) : Atom := .expression [.symbol "cons", first, rest]
def a := Atom.symbol "a"
def b := Atom.symbol "b"
def pair := Atom.expression [a, b]

def diagonal : Equation := ⟨"f", [.var "x", cell (.var "x") (.var "tail")], .symbol "hit"⟩
def openList : Equation := ⟨"f", [.var "x", cell (.var "y") (.var "tail")], .symbol "open"⟩
def exactList : Equation := ⟨"f", [.var "x", pair], .symbol "fixed"⟩
def nilList : Equation := ⟨"f", [.var "x", .expression []], .symbol "nil"⟩
def anyList : Equation := ⟨"f", [.var "x", .var "ys"], .symbol "other"⟩

def rows := [diagonal, nilList, exactList, openList, diagonal]
def exampleMatrix := matrix "f" rows

/-- Dispatch on the second column. A wildcard in that column as well
would instead put the first row in the fallback. -/
theorem later_column :
    first exampleMatrix = some 1 ∧ first (matrix "f" (rows ++ [anyList])) = none := by
  simp [first, exampleMatrix, matrix, rows, diagonal, nilList, exactList, openList,
    anyList, lower, cell, pair, a, b, fixed]
  decide +kernel

/-- The nonempty group has four rows, three of them open. -/
theorem four_rows :
    (specializePrefix ⟨View.cons,2⟩ (choose 1 exampleMatrix)).map Row.rule =
      [diagonal, exactList, openList, diagonal] := by
  simp [exampleMatrix, matrix, rows, diagonal, nilList, exactList, openList, lower,
    cell, pair, a, b, fixed, choose, promote, swap, specializePrefix]

def report : Observe Atom := fun eq read =>
  [eq.body, (read "x").getD (.symbol "missing")]

def later (_ : Equation) (tests : List Test) := promote 1 tests

theorem computed (vs : List Atom) :
    (visit first (fun eq => [eq]) (matrixWork exampleMatrix) exampleMatrix (vs.map inspect)).map
      (List.flatMap (checkedRow later [] vs report)) =
      some (rows.flatMap (direct [] vs report)) := by
  have law (eq : Equation) (ts : List Test) : Rearranges ts (later eq ts) :=
    .reorder (promote_perm 1 ts).symm
  have keep : rows.filter (fun eq => eq.head == "f") = rows := by
    simp [rows, diagonal, nilList, openList, exactList]
  exact (all_answers first later law [] vs "f" rows report).trans
    (by rw [keep])

/-- Both occurrences survive when the first argument is the head. -/
theorem duplicate :
    rows.flatMap (direct [] [a, pair] report) =
      [.symbol "hit", a, .symbol "fixed", a, .symbol "open", a, .symbol "hit", a] := by
  decide +kernel

/-- Same constructor path, but the equality check rejects both
diagonal occurrences. A failed arm must not bind x for the next one. -/
theorem off_diagonal :
    rows.flatMap (direct [] [b, pair] report) =
      [.symbol "fixed", b, .symbol "open", b] := by
  decide +kernel

/-- An empty list, a non-list and an omitted argument are different. -/
theorem boundaries :
    rows.flatMap (direct [] [a, .expression []] report) = [.symbol "nil", a] ∧
    rows.flatMap (direct [] [a, b] report) = [] ∧
    rows.flatMap (direct [] [a] report) = [] := by
  decide +kernel

/-- A fixed expression and an open list have different spellings.
Giving them distinct *exclusive* branches drops a matching occurrence. -/
theorem overlapping :
    exactList.arguments ≠ openList.arguments ∧
    direct [] [a, pair] report exactList ≠ [] ∧
    direct [] [a, pair] report openList ≠ [] ∧
    direct [] [a, pair] report exactList ≠
      [exactList, openList].flatMap (direct [] [a, pair] report) := by
  decide +kernel

/-- A last catch-all row is also an answer. Removing it from the
constructor branch is valid only if the fallback is tried as well. -/
theorem dropping_default :
    [exactList, anyList].flatMap (direct [] [b, pair] report) ≠
      direct [] [b, pair] report exactList := by
  decide +kernel

end Mettapedia.GSLT.Compilation.BottomUp.Columns.PeTTa.Controls
