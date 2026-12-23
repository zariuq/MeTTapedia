module

public import Mettapedia.Validation.Lean.PeTTa.NodeKeys

/-!
# Preconditions for creating a term

An existing child needs a unique summary in the current term table.
The key computation may extend the pair table, but it does not change
those summaries. In particular this accounts for reflected local types.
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

open Lean4Lean (VLevel)
open Serial (rowsAt)

def Available (s : State) (i : Nat) (summary : Marks) :=
  ∃ form, RowAt s (number i) form summary.row

inductive Ready (s : State) : Atom → Marks → Prop
  | bound (i : Nat) : Ready s (Leaf.bound i).node (Marks.summary (.bvar i))
  | nat (n : Nat) : Ready s (Leaf.nat n).node Marks.closed
  | str (cs : List Nat) : Ready s (Leaf.str cs).node Marks.closed
  | sort (l : VLevel) : Ready s (Leaf.sort (Universe.term l)).node (Marks.summary (.sort l))
  | const (id : Nat) (ls : List VLevel) :
      Ready s (Leaf.const id (ls.map Universe.term)).node ⟨0,0,ls.any Universe.uses,false⟩
  | proj (n i : Nat) : Ready s (Leaf.proj n i).node Marks.closed
  | localAt {n i : Nat} {m : Marks} : Available s i m →
      Ready s (Leaf.localAt n i).node ⟨0,n+1,m.levels,m.lets⟩
  | branch {i j : Nat} {l r : Marks} (k : Branch) :
      Available s i l → Available s j r →
      Ready s (k.node (number i) (number j)) (Marks.combine k l r)

variable {s t : State} {i : Nat} {x a : Atom} {v : Marks} {p : Program}

theorem Available.stays (h : Available s i v) (eq : rowsAt t termSlot = rowsAt s termSlot) :
    Available t i v := by
  obtain ⟨f,⟨rows,store,found⟩⟩ := h
  exact ⟨f,⟨rows,⟨eq.trans store.listed⟩,found⟩⟩

theorem Available.read (code : ReadsTerms p) (h : Available s i v) :
    Applies p s "kernel:marks" [number i] s [v.row] := by
  obtain ⟨_,row⟩ := h
  exact (code.lookup row).2

theorem Ready.stays (h : Ready s x v) (eq : rowsAt t termSlot = rowsAt s termSlot) :
    Ready t x v := by
  cases h with
  | bound => exact .bound _
  | nat => exact .nat _
  | str => exact .str _
  | sort => exact .sort _
  | const => exact .const _ _
  | proj => exact .proj _ _
  | localAt type => exact .localAt (type.stays eq)
  | branch k left right => exact .branch k (left.stays eq) (right.stays eq)

theorem Ready.keyable (h : Ready s x v) : Keyable x := by
  cases h with
  | bound => exact .bound _
  | nat => exact .nat _
  | sort l => exact .sort (Universe.level l)
  | const id ls =>
    apply Keyable.const
    apply Intern.SequenceOf.list
    intro x hit
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hit
    exact Universe.level l
  | str cs =>
    apply Keyable.str
    apply Intern.SequenceOf.list
    intro x hit
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hit
    exact .int n
  | proj => exact .plain .proj
  | localAt => exact .plain .localAt
  | branch k => exact .plain (.branch k)

theorem Ready.computed (code : ViewCode p) (h : Ready s x v)
    (inv : Invokes p s "kernel:marks-of" [x] t [a]) : t = s ∧ a = v.row := by
  have marks := code.leaf.marks
  cases h with
  | bound => exact (marks.bound _ _).identified inv
  | nat => exact (marks.plain _ (.nat _)).identified inv
  | str => exact (marks.plain _ (.str _)).identified inv
  | proj => exact (marks.plain _ (.proj _ _)).identified inv
  | sort l =>
    obtain ⟨l',rfl,same,out⟩ := code.leaf.sort inv
    cases Universe.term_injective same
    exact ⟨rfl,out⟩
  | const id ls =>
    obtain ⟨ls',rfl,same,out⟩ := code.leaf.constant inv
    cases List.map_injective_iff.mpr Universe.term_injective same
    exact ⟨rfl,out⟩
  | localAt type => exact (marks.local_at _ _ _ (type.read code.table)).identified inv
  | branch k left right =>
    exact (marks.branch _ k (left.read code.table) (right.read code.table)).identified inv

end Terms

end Mettapedia.Validation.Lean.PeTTa
