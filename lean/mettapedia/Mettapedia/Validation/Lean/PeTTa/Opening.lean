module

public import Mettapedia.Validation.Lean.PeTTa.ImageMemory

/-!
# Simultaneous opening on the shared graph

The argument at offset zero replaces the nearest binder outside the
cutoff. Opening is partial at a missing argument. The replacement trees
are inserted as given, and a separate readback result accounts for the
scope of those trees. A cache entry describes a successful operation
in the graph in which it was written.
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

open Intern (Encodes Operation Table)

/-- Left children stay at the same depth. A right child crosses a
binder precisely for a lambda, a product or the body of a let. -/
def Tree.opened (args : List Tree) (depth : Nat) : Tree → Option Tree
  | .leaf (.bound i) => if i < depth then some (.leaf (.bound i)) else args[i-depth]?
  | .leaf l => some (.leaf l)
  | .fork k a b => do
      let x ← a.opened args depth
      let y ← b.opened args (depth + k.under)
      return .fork k x y

theorem Tree.opened_skip {x : Tree} {d : Nat} (low : x.extent ≤ d) (args : List Tree) :
    x.opened args d = some x := by
  induction x generalizing d with
  | leaf l =>
    cases l <;> try rfl
    rename_i i
    rw [opened,ite_eq_left (show i < d from low)]
  | fork k a b l r =>
    rw [extent,max_le_iff] at low
    have right : b.extent ≤ d + k.under := Nat.sub_le_iff_le_add.mp low.2
    rw [opened,l low.1,r right]
    rfl

namespace Opening

abbrev Args := List (Nat × Tree)
def values (xs : Args) := xs.map Prod.snd
def refs (xs : Args) := xs.map (fun x => number x.1)
def op (xs : Args) := openOp (refs xs)
def Present (ns : List Node) (xs : Args) := ∀ iv ∈ xs, Read ns iv.1 iv.2

variable {ns ms : List Node} {xs ys : Args} {p : Program} {s : State} {m : Table}
  {i d : Nat} {x : Tree} {value : Atom}

theorem op_sorted (xs : Args) : Operation (op xs) := by
  apply Intern.Operation.openArgs
  apply Intern.SequenceOf.list
  intro arg inList
  obtain ⟨entry,_,rfl⟩ := List.mem_map.mp inList
  exact .int _

theorem Present.more (h : Present ns xs) (inc : List.IsPrefix ns ms) :
    Present ms xs := fun _ mem => (h _ mem).more inc

theorem Present.same (h : Present ns xs) (k : Present ns ys) (store : Store p s m ns)
    (eq : refs xs = refs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [refs]
  | cons a xs ih =>
    cases ys with
    | nil => simp [refs] at eq
    | cons b ys =>
      obtain ⟨i,x⟩ := a
      obtain ⟨j,y⟩ := b
      simp only [refs,List.map_cons,List.cons.injEq,Intern.number_inj] at eq
      obtain ⟨rfl,same⟩ := eq
      have left : Read ns i x := h _ List.mem_cons_self
      have right : Read ns i y := k _ List.mem_cons_self
      rw [left.unique right store]
      exact congrArg (List.cons _) (ih (fun _ m => h _ (.tail _ m))
        (fun _ m => k _ (.tail _ m)) same)

/-- An opening certificate stores the simultaneous substitution and
the two readbacks which it connects. -/
inductive Certificate (ns : List Node) : Atom → Atom → Atom → Atom → Prop
  | made {xs : Args} {d i j : Nat} {x y : Tree} :
      Present ns xs → Read ns i x → x.opened (values xs) d = some y → Read ns j y →
      Certificate ns (op xs) (number d) (number i) (number j)

def law : ImageLaw where
  fact := Certificate
  more inc h := by
    cases h with
    | made valid before result after =>
      exact .made (valid.more inc) (before.more inc) result (after.more inc)

def Answer (ns : List Node) (xs : Args) (d : Nat) (x : Tree) (value : Atom) : Prop :=
  ∃ (j : Nat) (y : Tree), value = number j ∧ x.opened (values xs) d = some y ∧ Read ns j y

theorem Certificate.read (h : Certificate ns (op xs) (number d) (number i) value)
    (store : Store p s m ns) (valid : Present ns xs) (before : Read ns i x) :
    Answer ns xs d x value := by
  generalize eqOp : op xs = action, eqCut : number d = cut, eqId : number i = source at h
  cases h with
  | @made ys b j out input result old prior computed after =>
    have args : refs xs = refs ys := by simpa [op,openOp,Syntax.opening,form] using eqOp
    cases valid.same old store args
    cases Intern.number_inj.mp eqCut
    cases Intern.number_inj.mp eqId
    cases before.unique prior store
    exact ⟨_,_,rfl,computed,after⟩

theorem Answer.certificate (answer : Answer ns xs d x value)
    (valid : Present ns xs) (before : Read ns i x) :
    Certificate ns (op xs) (number d) (number i) value := by
  obtain ⟨_,_,rfl,result,after⟩ := answer
  exact .made valid before result after

end Opening

end Terms

end Mettapedia.Validation.Lean.PeTTa
