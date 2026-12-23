module

public import Mettapedia.Validation.Lean.PeTTa.Selections
public import Mettapedia.Validation.Lean.PeTTa.MarksLeaves

/-!
# Fields of a stored term

The form and the summary are projections of one row. Both operations
require a unique occurrence, even if duplicate rows would have agreed.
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

namespace Terms

open Serial (rowsAt selected Columns)

structure TermRow where
  id : Atom
  node : Atom
  marks : Atom

def TermRow.row (r : TermRow) := form "Term" [r.id,r.node,r.marks]

namespace Syntax

def lookup (x y : String) := form "Term" [.var "e",.var x,.var y]
def getForm := Index.one termSlot (lookup "form" "_marks") (.var "form")
def getMarks := Index.one termSlot (lookup "_form" "marks") (.var "marks")

end Syntax

structure ReadsTerms (p : Program) : Prop where
  only : LookupSource p
  entry : Definition p "kernel:form" [.var "e"] Syntax.getForm
  marks : Definition p "kernel:marks" [.var "e"] Syntax.getMarks

def entries (rows : List TermRow) (id : Atom) := rows.filter fun d => d.id = id

structure Stores (s : State) (rows : List TermRow) : Prop where
  listed : rowsAt s termSlot = rows.map TermRow.row

variable {p : Program} {s t : State} {id x a : Atom} {rows : List TermRow}

theorem form_hits (rows : List TermRow) (id : Atom) :
    selected [("e",id)] (Syntax.lookup "form" "_marks") (.var "form") (rows.map TermRow.row) =
      (entries rows id).map TermRow.node := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    unfold entries selected at *
    simp only [List.map_cons,List.filterMap_cons,ih,List.filter_cons]
    simp [Syntax.lookup,TermRow.row,form,matchValue,matchValue.matchValues,
      Mettapedia.Languages.ProcessCalculi.MORK.matchAtom,Subst.lookup,applySubst]
    split <;> simp_all

theorem mark_hits (rows : List TermRow) (id : Atom) :
    selected [("e",id)] (Syntax.lookup "_form" "marks") (.var "marks") (rows.map TermRow.row) =
      (entries rows id).map TermRow.marks := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    unfold entries selected at *
    simp only [List.map_cons,List.filterMap_cons,ih,List.filter_cons]
    simp [Syntax.lookup,TermRow.row,form,matchValue,matchValue.matchValues,
      Mettapedia.Languages.ProcessCalculi.MORK.matchAtom,Subst.lookup,applySubst]
    split <;> simp_all

theorem ReadsTerms.node_at (code : ReadsTerms p) (memory : Stores s rows) (id : Atom) :
    Applies p s "kernel:form" [id] s (PeTTa.only ((entries rows id).map TermRow.node)) := by
  have act := Index.unique (values := [id]) (b := [("e",id)]) code.only code.entry
    (.one "form") (by with_unfolding_all rfl) s
  rw [memory.listed,form_hits] at act
  exact act

theorem ReadsTerms.marks_at (code : ReadsTerms p) (memory : Stores s rows) (id : Atom) :
    Applies p s "kernel:marks" [id] s (PeTTa.only ((entries rows id).map TermRow.marks)) := by
  have act := Index.unique (values := [id]) (b := [("e",id)]) code.only code.marks
    (.one "marks") (by with_unfolding_all rfl) s
  rw [memory.listed,mark_hits] at act
  exact act

theorem ReadsTerms.shared (code : ReadsTerms p) (memory : Stores s rows)
    (read : Invokes p s "kernel:form" [id] t [x]) :
    t = s ∧ ∃ d : TermRow, entries rows id = [d] ∧ d.node = x ∧
      Applies p s "kernel:marks" [id] s [d.marks] := by
  obtain ⟨rfl,same⟩ := read.identify (code.node_at memory id)
  have marks := code.marks_at memory id
  have unique := only_one.mp same.symm
  cases eq : entries rows id with
  | nil => simp [eq] at unique
  | cons d more =>
    rw [eq] at marks unique
    simp at unique
    obtain ⟨rfl,rfl⟩ := unique
    exact ⟨rfl,d,rfl,rfl,marks⟩

theorem ReadsTerms.duplicate (code : ReadsTerms p) (memory : Stores s rows) {d e : TermRow}
    (two : entries rows id = [d,e]) :
    Applies p s "kernel:form" [id] s [] ∧ Applies p s "kernel:marks" [id] s [] := by
  have node := code.node_at memory id
  have marks := code.marks_at memory id
  rw [two] at node marks
  exact ⟨node,marks⟩

end Terms

end Mettapedia.Validation.Lean.PeTTa
