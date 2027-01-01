module

public import Mettapedia.GSLT.Compilation.BottomUp.ColumnLists
public import Mettapedia.GSLT.Compilation.BottomUp.ColumnPrice
public import Mettapedia.GSLT.Compilation.AnswerSearch.CompiledPrograms

/-!
# Installing a column decision at the PeTTa call boundary

Each attempt checks the original patterns once a row survives the
shared structural tests. Other implementations can use the same result
by proving that their per-row binding operations select those same
continuations. Distinguish matching no row from keeping a stuck term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Columns.PeTTa

open Mettapedia.GSLT.LanguageDef.OrderedPatternMatrixCompilation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program Equation matchValue)
open Eval (Control clauses)
open AnswerSearch AnswerSearch.PeTTaExecution

/-- Select the static name first. Every occurrence has its own row. -/
def matrix (name : String) (eqs : List Equation) : Matrix View Equation :=
  (eqs.filter (fun eq => eq.head == name)).map fun eq => ⟨eq, eq.arguments.map lower⟩

def attempt (xs : List Atom) (eq : Equation) : List Control :=
  match matchValue.matchValues [] eq.arguments xs with
  | none => []
  | some bindings => [.evaluate bindings eq.body]

theorem attempts (name : String) (eqs : List Equation) (xs : List Atom) :
    runMatrixAll (attempt xs) (matrix name eqs) (xs.map inspect) =
      eqs.filterMap fun eq =>
        if eq.head = name then
          (matchValue.matchValues [] eq.arguments xs).map fun env => .evaluate env eq.body
        else none := by
  induction eqs with
  | nil => rfl
  | cons eq rest ih =>
    by_cases same : eq.head = name
    · simp only [matrix, List.filter_cons, beq_iff_eq.mpr same, ↓reduceIte, List.map_cons,
        List.filterMap_cons, runMatrixAll] at ih ⊢
      cases matched : matchValue.matchValues [] eq.arguments xs with
      | none => simp [attempt, matched, ih]
      | some env =>
        have ok := successful_fields matched
        simp [attempt, matched, ok, ih, same]
    · simp [matrix, same] at ih ⊢
      exact ih

/-- All observations, including empty selections, repeated rows and
first success, receive exactly the original list of continuations.
No term of the interpreter is evaluated to pick the column. -/
theorem clause_selection (pick : Strategy View Equation) (p : Program)
    (name : String) (xs : List Atom) :
    let m := matrix name p.equations
    (visit pick (fun eq => [eq]) (matrixWork m) m (xs.map inspect)).map
        (List.flatMap (attempt xs)) = some (clauses p name xs) ∧
    emitted pick (matrixWork m) m ≤ matrixWork m := by
  dsimp only
  rw [dispatch, attempts]
  exact ⟨rfl, linear ..⟩

/-- The selected matrix can supply the row premise of the general
PeTTa execution theorem for a whole mutually recursive definition. -/
theorem by_columns {Q V : Type} {L : Layout Q V} {p : Program} {D : Definition Q V}
    (pick : Strategy View Equation)
    (arity : ∀ q, CompletedEquations.OrdinaryCall p (L.head q) (L.inputs q))
    (rows : ∀ q,
      let m := matrix (L.head q) p.equations
      ∃ cs, (visit pick (fun eq => [eq]) (matrixWork m) m ((L.inputs q).map inspect)).map
        (List.flatMap (attempt (L.inputs q))) = some cs ∧
        Selection L p (compile D q) cs)
    (faithful : Function.Injective L.encode)
    (q : Q) (w z : CompletedEquations.World) (b : Multiset V) :
    ReturnsBag L p q w b z ↔ D.Ends .written q b ∧ w = z := by
  have impl : Implements L p (compile D) := by
    refine ⟨arity, fun i => ?_⟩
    obtain ⟨cs, chosen, shape⟩ := rows i
    have same := Option.some.inj (chosen.symm.trans (clause_selection pick p (L.head i) (L.inputs i)).1)
    subst cs
    exact shape
  rw [impl.bag_iff faithful, compile_iff]

end Mettapedia.GSLT.Compilation.BottomUp.Columns.PeTTa
