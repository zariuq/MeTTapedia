module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Compose
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Clear

/-!
# Reading columns from a named space

A selection with a variable or a constructor of variables as its
result returns one item per matching row. Reading all the results
preserves the original state and the order and multiplicity of rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


open SpaceSemantics (matchValue)
open NamedSpaces (Name)

variable {p : Program} {s : State} {b : Subst} {head : String} {x pat result : Atom}
  {slot : Name} {fields : List String}

inductive Columns (p : Program) : Atom → Prop
  | one (key : String) : Columns p (.var key)
  | tuple (head : String) (fields : List String) :
      DeclarativeSpec.controlForm (form head (fields.map Atom.var)) = false →
      callable p head = false → Columns p (form head (fields.map Atom.var))

private theorem outputs_of_vars (p : Program) (s : State) (b : Subst) (keys : List String) :
    Outputs p b s (keys.map Atom.var) s (applySubst.applySubstList b (keys.map Atom.var)) := by
  induction keys with
  | nil => exact .nil _
  | cons key more ih => exact .cons (Returns.variable p s b key) ih

theorem Columns.values (cols : Columns p result) (s : State) (b : Subst) :
    Returns p s b result s [applySubst b result] := by
  cases cols with
  | one key => exact Returns.variable p s b key
  | tuple name keys plain inert => exact Returns.fields (outputs_of_vars p s b keys) plain inert

def selection (slot : Name) (pat result : Atom) :=
  form "collapse" [form "match" [.symbol slot.1,pat,result]]

def selected (b : Subst) (pat result : Atom) (rows : List Atom) : List Atom :=
  rows.filterMap fun row => (matchValue b pat row).map fun env => applySubst env result

theorem Columns.query (cols : Columns p result) (s : State) (b : Subst) (slot : Name) (pat : Atom) :
    Returns p s b (selection slot pat result) s [.expression (selected b pat result (rowsAt s slot))] :=
  Returns.query (rows := rowsAt s slot) (Returns.symbol _ _ _ slot.1) (by
    rw [show Effects.readHandle (.symbol slot.1) = some (.namedSpace slot) from
      Effects.readHandle_handleValue (.namedSpace slot)]
    rfl)
    (fun env => applySubst env result) (fun _ env _ => cols.values s env)

theorem Columns.collected {t : State} (cols : Columns p result)
    (run : Gives p s b (selection slot pat result) t x) :
    t = s ∧ x = .expression (selected b pat result (rowsAt s slot)) := by
  simpa only [List.cons.injEq, and_true] using run.identify (cols.query s b slot pat)

theorem selected_mem {xs : List Atom} :
    x ∈ selected b pat result xs ↔
      ∃ row ∈ xs, ∃ env, matchValue b pat row = some env ∧ applySubst env result = x := by
  simp [selected, List.mem_filterMap]

theorem selected_append (b : Subst) (pat result : Atom) (xs ys : List Atom) :
    selected b pat result (xs ++ ys) = selected b pat result xs ++ selected b pat result ys := by
  simp [selected]

theorem selected_map {α : Type} (b : Subst) (pat result : Atom) (rows : List α)
    (row : α → Atom) (item : α → Option Atom)
    (compute : ∀ x, ((matchValue b pat (row x)).map fun env => applySubst env result) = item x) :
    selected b pat result (rows.map row) = rows.filterMap item := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [selected, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [compute, ih]

end Mettapedia.Languages.MeTTa.PeTTa.Serial
