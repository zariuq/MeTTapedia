module

public import Mettapedia.GSLT.Compilation.BottomUp.ResidualVisit

/-!
# Realizing the visitor as ordinary PeTTa equations

The operand is carried as a list value. The matcher of the target
language opens it at the head of the helper equation. Every matching
row is retained, including the second identical row in the variant.
This is a proof about all lists and worlds in the declarative machine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Residual.Visit

open AnswerSearch AnswerSearch.PeTTaExecution
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program Equation)
open Eval (Control clauses)
open CompletedEquations

/-- The pattern named `cons` is a view of an expression. A list operand
does not contain that name unless an element actually has that name. -/
def list (xs : List String) : Atom := .expression (xs.map .symbol)

theorem spelling_changes_answer :
    SpaceSemantics.matchValue [] (.expression [.symbol "cons", .var "x", .var "xs"])
      (.expression [.symbol "cons", .symbol "a", list []]) =
      some [("xs", .expression [.symbol "a", list []]), ("x", .symbol "cons")] ∧
    SpaceSemantics.matchValue [] (.expression [.symbol "cons", .var "x", .var "xs"])
      (list ["a"]) = some [("xs", list []), ("x", .symbol "a")] := by
  simp [list, SpaceSemantics.matchValue, matchAtom, Subst.lookup, List.find?]

def layout : Layout (Bool × List String) String where
  head q := if q.1 then "visit" else "reportEach"
  inputs q := [list q.2]
  encode := .symbol

def delegateBody : Atom :=
  .expression [.symbol "let", .var "v", .expression [.symbol "reportEach", .var "xs"], .var "v"]

def row (body : Atom) : Equation :=
  ⟨"reportEach", [.expression [.symbol "cons", .var "x", .var "xs"]], body⟩

def written (twice : Bool) : Program where
  declarations := []
  equations :=
    [⟨"visit", [.var "xs"], delegateBody⟩, row (.var "x"), row delegateBody] ++
    if twice then [row (.var "x")] else []

theorem ordinary (twice : Bool) (q : Bool × List String) :
    OrdinaryCall (written twice) (layout.head q) (layout.inputs q) := by
  obtain ⟨which, xs⟩ := q
  cases which <;> cases twice <;> exact ⟨rfl, rfl, rfl, List.mem_cons_self⟩

theorem selected_rows (twice : Bool) (q : Bool × List String) :
    layout.rows (written twice) q =
      match q with
      | (true, xs) => [.evaluate [("xs", list xs)] delegateBody]
      | (false, []) => []
      | (false, x :: xs) =>
        let env := [("xs", list xs), ("x", Atom.symbol x)]
        [.evaluate env (.var "x"), .evaluate env delegateBody] ++
        if twice then [.evaluate env (.var "x")] else [] := by
  obtain ⟨which, xs⟩ := q
  cases which <;> cases xs <;> cases twice <;>
    simp [Layout.rows, layout, written, row, clauses, list,
      SpaceSemantics.matchValue.matchValues, SpaceSemantics.matchValue,
      matchAtom, Subst.lookup, List.find?]

theorem forwards (twice : Bool) (xs : List String) {env : Subst}
    (found : env.lookup "xs" = some (list xs)) (fresh : env.lookup "v" = none) :
    Body layout (written twice) (.letE (.call (false,xs)) .quote) env delegateBody :=
  .bind fresh (.call ⟨ordinary twice (false,xs), rfl, .cons (.bound "xs" (list xs) found) (.nil _)⟩)
    fun _ => .bound rfl

theorem realizes (twice : Bool) : Implements layout (written twice) (program twice) := by
  refine ⟨ordinary twice, ?_⟩
  rintro ⟨which, xs⟩
  rw [selected_rows]
  cases which with
  | true =>
    rw [show (true, xs) = arguments.call symbol (.visit xs) from rfl, entry]
    cases twice <;> exact .join (left := [_]) (right := []) (.one (forwards _ xs rfl rfl)) .none
  | false =>
    rw [show (false, xs) = arguments.call symbol (.each xs) from rfl, entry]
    cases xs with
    | nil => cases twice <;> exact .none
    | cons x xs =>
      cases twice
      · exact .join (left := [_]) (right := [_]) (.one (.bound rfl))
          (.join (left := [_]) (right := []) (.one (forwards _ xs rfl rfl)) .none)
      · exact .join (left := [_]) (right := [_,_]) (.one (.bound rfl))
          (.join (left := [_]) (right := [_]) (.one (forwards _ xs rfl rfl))
            (.join (left := [_]) (right := []) (.one (.bound rfl)) .none))

theorem answers (twice : Bool) (xs : List String) (w z : World) (bag : Multiset String) :
    ReturnsBag layout (written twice) (true,xs) w bag z ↔
      (definition twice).Ends .written (.visit xs) bag ∧ w = z :=
  (ready twice).petta discover.share (realizes twice)
    (fun _ _ h => Atom.symbol.inj h) (q := .visit xs) (.root List.mem_cons_self) bag w z

end Mettapedia.GSLT.Compilation.BottomUp.Residual.Visit
