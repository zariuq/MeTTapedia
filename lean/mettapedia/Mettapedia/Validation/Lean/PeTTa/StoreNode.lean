module

public import Mettapedia.Validation.Lean.PeTTa.NodeAdmission

/-!
# The two writes performed on a node miss

A new reference comes from the same supply as pair numbers. It goes
into the forward index and the table of terms. A hit returns the
existing number without recomputing the marks.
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

open Serial (rowsAt replaceRows selected Columns)
open Intern (Table Holds)

namespace Syntax

def forward := form "Node" [.var "key",.var "e"]
def reverseRow := form "Term" [.var "e",.var "form",.var "marks"]
def saveIndex := form "add-atom" [.symbol "&kernel:nodes",forward]
def saveRow := form "add-atom" [.symbol "&kernel:terms",reverseRow]
def insertNode := form "let*" [.expression [
    .expression [.var "marks",form "kernel:marks-of" [.var "form"]],
    .expression [.var "e",Intern.Syntax.request],
    .expression [.var "_node",saveIndex],.expression [.var "_term",saveRow]],.var "e"]
def atKey := Serial.selection nodeSlot forward (.var "e")
def allocation := casesOn atKey [
    (singletonPattern (.var "e"),.var "e"),(.expression [],insertNode)]
def buildNode := form "let" [.var "key",form "kernel:key" [.var "form"],allocation]
def bindings (x key : Atom) : Subst := [("key",key),("form",x)]

end Syntax

structure Builds (p : Program) : Prop where
  view : ViewCode p
  keys : Keys p
  node : Definition p "kernel:node" [.var "form"] Syntax.buildNode

def indexed (s : State) (x key : Atom) :=
  selected (Syntax.bindings x key) Syntax.forward (.var "e") (rowsAt s nodeSlot)

def register (s : State) (m : Table) (key : Atom) :=
  replaceRows (Intern.advance s m) nodeSlot
    (rowsAt s nodeSlot ++ [form "Node" [key,number m.next]])

def save (s : State) (m : Table) (key x : Atom) (v : Marks) :=
  replaceRows (register s m key) termSlot
    (rowsAt s termSlot ++ [(TermRow.mk (number m.next) x v.row).row])

variable {p : Program} {s t : State} {x key a : Atom} {v : Marks} {m : Table}

private theorem Builds.create (code : Builds p) (memory : Holds m s) (ready : Ready s x v)
    (act : Gives p s (Syntax.bindings x key) Syntax.insertNode t a) :
    t = save s m key x v ∧ a = number m.next ∧
    Invokes p s "kernel:marks-of" [x] s [v.row] := by
  obtain ⟨writing,_,steps,out⟩ := Gives.bindings act
  obtain ⟨afterMarks,_,_,compute,mark,tail⟩ := steps.prefix
  have computed := compute.argument code.view.leaf.marks.entry.dispatch rfl (v := x) rfl
  obtain ⟨stateEq,markEq⟩ := ready.computed code.view computed
  subst afterMarks
  rw [markEq] at computed mark
  obtain ⟨_,b,_,next,bound,rest⟩ := tail.prefix
  obtain ⟨_,fn⟩ := code.keys.numbering.allocation.fresh
  have fresh : Invokes p s "kernel:fresh" [] _ [_] := ⟨_,_,fn.dispatch.enter rfl next⟩
  obtain ⟨stateEq,numberEq⟩ := code.keys.numbering.allocation.allocate memory fresh
  rw [numberEq] at bound
  rw [stateEq] at rest
  have id := Serial.bound_variable bound
  have preserve := Subst.lookupExtends_trans (Serial.binding_preserves mark) (Serial.binding_preserves bound)
  obtain ⟨_,c,_,idx,one,more⟩ := rest.prefix
  obtain ⟨written,_⟩ := Gives.insert nodeSlot idx
  have index : applySubst b Syntax.forward = form "Node" [key,number m.next] := by
    simp [Syntax.forward,form,applySubst,applySubst.applySubstList,id,preserve "key" key rfl]
  rw [index] at written
  have placed : register s m key = _ := Option.some.inj written
  rw [← placed] at more
  obtain ⟨_,_,_,row,_,done⟩ := more.prefix
  cases done
  obtain ⟨stored,_⟩ := Gives.insert termSlot row
  have extra := Serial.binding_preserves one
  have contents : applySubst c Syntax.reverseRow = (TermRow.mk (number m.next) x v.row).row := by
    simp [Syntax.reverseRow,TermRow.row,form,applySubst,applySubst.applySubstList,
      extra _ _ id,extra _ _ (preserve "form" x rfl),
      extra _ _ (Serial.binding_preserves bound _ _ (Serial.bound_variable mark))]
  rw [contents] at stored
  have final : save s m key x v = writing := by
    have result : replaceRows (register s m key) termSlot
        (rowsAt (register s m key) termSlot ++ [(TermRow.mk (number m.next) x v.row).row]) = _ :=
      Option.some.inj stored
    have kept : rowsAt (register s m key) termSlot = rowsAt s termSlot := by
      rw [register,Serial.rows_replace,ite_eq_right (by decide : termSlot ≠ nodeSlot)]
      rfl
    rw [kept] at result
    exact result
  obtain ⟨after,ans⟩ := out.lookup (more.extends_lookup _ _ (extra _ _ id))
  exact ⟨after.trans final.symm,ans,computed⟩

inductive Placement (p : Program) (s : State) (m : Table) (x key : Atom) (v : Marks) :
    State → Atom → Prop
  | hit {id : Atom} : indexed s x key = [id] → Placement p s m x key v s id
  | insert : indexed s x key = [] → Invokes p s "kernel:marks-of" [x] s [v.row] →
      Placement p s m x key v (save s m key x v) (number m.next)

theorem Builds.place (code : Builds p) (memory : Holds m s) (ready : Ready s x v)
    (call : Invokes p s "kernel:node" [x] t [a]) :
    ∃ (q : Table) (u : State) (k : Atom), Intern.Extension m s q u ∧ Key q x k ∧
      Placement p u q x k v t a := by
  obtain ⟨mid,k,_,get,binding,act⟩ := Gives.bind (code.node.unary_var call)
  obtain ⟨q,ext,formed⟩ := code.keys.run memory ready.keyable
    (get.argument code.keys.entry.dispatch rfl (v := x) rfl)
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro a eq; cases eq)] at binding
  with_unfolding_all change some (Syntax.bindings x k) = some _ at binding
  rw [← Option.some.inj binding] at act
  refine ⟨q,_,k,ext,formed,?_⟩
  obtain ⟨_,_,_,_,read,chosen,body⟩ := Gives.casesOn act
  have query := (Columns.one (p := p) "e").query mid (Syntax.bindings x k) nodeSlot Syntax.forward
  obtain ⟨rfl,result⟩ := read.identify query
  rw [(List.cons.inj result).1] at chosen
  rcases Serial.select_cons chosen with ⟨hit,rfl⟩ | ⟨_,last⟩
  · obtain ⟨_,single,assigned⟩ := Serial.singleton_match hit
    obtain ⟨rfl,rfl⟩ := body.lookup (Serial.matched_variable assigned)
    exact .hit single
  · obtain ⟨empty,rfl⟩ := Serial.select_single last
    obtain ⟨vacant,rfl⟩ := Serial.match_empty empty
    have current := ready.stays (ext.rows termSlot (by decide))
    obtain ⟨rfl,rfl,computed⟩ := code.create ext.view current body
    exact .insert (Atom.expression.inj vacant) computed

end Terms

end Mettapedia.Validation.Lean.PeTTa
