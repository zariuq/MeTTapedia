module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Columns
public import Mettapedia.Validation.Lean.PeTTa.Replay

/-!
# Single-row queries in a checking session

The readout of an index depends on all matching rows. No answer
can come from a missing key or from an ambiguous key. In particular
a test for absence needs the table's uniqueness invariant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

open Serial (rowsAt selected selection Columns)

namespace Index

def one (slot : NamedSpaces.Name) (pat result : Atom) :=
  form "kernel:only" [selection slot pat result]

variable {p : Program} {s t : State} {b : Subst} {head : String}
  {params values answers : List Atom} {slot : NamedSpaces.Name}
  {pat result v : Atom}

theorem unique (code : LookupSource p)
    (fn : Definition p head params (one slot pat result))
    (columns : Columns p result) (matchArgs : matchValue.matchValues [] params values = some b)
    (s : State) :
    Applies p s head values s (only (selected b pat result (rowsAt s slot))) :=
  fn.invoke matchArgs (code.unique.dispatch.unary rfl
    (columns.query _ _ _ _) (code.only _))

theorem exact_result (code : LookupSource p)
    (fn : Definition p head params (one slot pat result))
    (columns : Columns p result) (matchArgs : matchValue.matchValues [] params values = some b)
    (run : Invokes p s head values t answers) :
    t = s ∧ answers = only (selected b pat result (rowsAt s slot)) :=
  run.identify (unique code fn columns matchArgs _)

theorem found (code : LookupSource p)
    (fn : Definition p head params (one slot pat result))
    (columns : Columns p result) (matchArgs : matchValue.matchValues [] params values = some b)
    (run : Invokes p s head values t [v]) :
    t = s ∧ selected b pat result (rowsAt s slot) = [v] := by
  obtain ⟨same, hits⟩ := exact_result code fn columns matchArgs run
  exact ⟨same, only_one.mp hits.symm⟩

/-- Distinct keys make a failed unique lookup a genuine absence test. -/
theorem only_nil {α : Type} {β : Type} [DecidableEq β] (key : α → β) (value : α → Atom)
    (rows : List α) (distinct : (rows.map key).Nodup) (x : β) :
    only (rows.filterMap fun row => if key row = x then some (value row) else none) = [] ↔
      x ∉ rows.map key := by
  induction rows with
  | nil => simp [only]
  | cons a rows ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    by_cases same : key a = x
    · subst x
      have empty : (rows.filterMap fun row => if key row = key a then some (value row) else none) = [] :=
        List.filterMap_eq_nil_iff.mpr fun r hr => by
          have diff : key r ≠ key a := by
            intro eq
            exact distinct.1 (List.mem_map.mpr ⟨r, hr, eq⟩)
          simp [diff]
      simp only [List.filterMap_cons, ite_true, empty, only, List.map_cons]
      simp
    · simp [same, Ne.symm same, ih distinct.2]

theorem member {α : Type} {β : Type} [DecidableEq β] (key : α → β) (value : α → Atom)
    {rows : List α} {x : β} {v : Atom}
    (found : (rows.filterMap fun row => if key row = x then some (value row) else none) = [v]) :
    ∃ row ∈ rows, key row = x ∧ v = value row := by
  have mem : v ∈ rows.filterMap fun row => if key row = x then some (value row) else none := by simp [found]
  obtain ⟨row, index, eq⟩ := List.mem_filterMap.mp mem
  split at eq
  · exact ⟨_, index, by assumption, (Option.some.inj eq).symm⟩
  · contradiction

end Index

end Mettapedia.Validation.Lean.PeTTa
