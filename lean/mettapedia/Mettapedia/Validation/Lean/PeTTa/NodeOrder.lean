module

public import Mettapedia.Validation.Lean.PeTTa.OpenChange

/-!
# Stability of node descriptions under allocation

A node's two children are interpreted in the current table. Pull each
lookup back to the row used for it, then transport those rows to any
larger table with the same prefix. This makes consistency of the
metadata available on a cache hit as well as a fresh insertion.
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

open Intern (Table Grows)
open Serial (rowsAt)

/-- An identifier and its contents, ignoring the private search key. -/
def Located (nodes : List Node) (i : Nat) (x : Atom) (v : Marks) : Prop :=
  ∃ n ∈ nodes, n.id = i ∧ n.node = x ∧ n.marks = v

variable {p : Program} {s t : State} {m q : Table} {ns ms : List Node}
  {x y : Atom} {v w : Marks} {i j : Nat}

theorem Located.more (h : Located ns i x v) (sub : List.IsPrefix ns ms) :
    Located ms i x v := by
  obtain ⟨n,mem,rest⟩ := h
  exact ⟨n,sub.subset mem,rest⟩

theorem Located.lookup (h : Located ns i x v) (store : Store p s m ns) :
    RowAt s (number i) x v.row := by
  obtain ⟨n,mem,rfl,rfl,rfl⟩ := h
  exact ⟨_,store.backward,store.byId n mem⟩

theorem Located.available (h : Located ns i x v) (store : Store p s m ns) :
    Available s i v := ⟨_,h.lookup store⟩

theorem TermRow.inj : Function.Injective TermRow.row := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ eq
  cases eq
  rfl

theorem RowAt.unique {id a b : Atom} (l : RowAt s id x a) (r : RowAt s id y b) :
    x = y ∧ a = b := by
  obtain ⟨rs,hr,atL⟩ := l.found
  obtain ⟨ss,hs,atR⟩ := r.found
  have eq := List.map_injective_iff.mpr TermRow.inj (hr.listed.symm.trans hs.listed)
  subst ss
  rw [atL] at atR
  cases atR
  exact ⟨rfl,rfl⟩

theorem Available.unique (l : Available s i v) (r : Available s i w) : v = w := by
  obtain ⟨_,hl⟩ := l
  obtain ⟨_,hr⟩ := r
  exact Marks.row_injective (hl.unique hr).2

theorem Located.unique (l : Located ns i x v) (r : Located ns i y w) (store : Store p s m ns) :
    x = y ∧ v = w := by
  obtain ⟨eq,same⟩ := (l.lookup store).unique (r.lookup store)
  exact ⟨eq,Marks.row_injective same⟩

theorem RowAt.locate (h : RowAt s (number i) x v.row) (store : Store p s m ns) :
    Located ns i x v := by
  obtain ⟨rs,hr,found⟩ := h.found
  have eq := List.map_injective_iff.mpr TermRow.inj (hr.listed.symm.trans store.backward.listed)
  subst rs
  have mem : TermRow.mk (number i) x v.row ∈ entries (ns.map Node.info) (number i) :=
    found.symm ▸ List.mem_cons_self
  obtain ⟨n,h,matchRow⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  obtain ⟨same,shape,marks⟩ := TermRow.mk.inj matchRow
  exact ⟨n,h,Intern.number_inj.mp same,shape,Marks.row_injective marks⟩

theorem Available.more (h : Available s i v) (old : Store p s m ns)
    (sub : List.IsPrefix ns ms) (now : Store p t q ms) : Available t i v := by
  obtain ⟨_,read⟩ := h
  exact ((read.locate old).more sub).available now

theorem Ready.more (ready : Ready s x v) (old : Store p s m ns)
    (sub : List.IsPrefix ns ms) (now : Store p t q ms) : Ready t x v := by
  cases ready with
  | bound => exact .bound _
  | nat => exact .nat _
  | str => exact .str _
  | sort => exact .sort _
  | const => exact .const _ _
  | proj => exact .proj _ _
  | localAt ty => exact .localAt (ty.more old sub now)
  | branch k left right => exact .branch k (left.more old sub now) (right.more old sub now)

/-- A node always has the marks obtained from its present children. -/
structure Coherent (p : Program) (s : State) (m : Table) (ns : List Node) : Prop
    extends Store p s m ns where
  ready : ∀ n ∈ ns, Ready s n.node n.marks

theorem Coherent.start (init : Initial s) : Coherent p s Intern.initial [] :=
  ⟨Store.start init, by simp⟩

theorem Coherent.same (h : Coherent p s m ns) (ext : Intern.Extension m s q t) :
    Coherent p t q ns :=
  ⟨h.toStore.same ext, fun n mem => (h.ready _ mem).stays (ext.rows termSlot (by decide))⟩

theorem Coherent.add {key : Atom} (h : Coherent p s m ns) (cert : Key m x key)
    (miss : atKey ns key = []) (input : Ready s x v)
    (made : Invokes p s "kernel:marks-of" [x] s [v.row]) :
    Coherent p (save s m key x v) m.reserve (ns ++ [⟨m.next,key,x,v⟩]) := by
  have final := h.toStore.add cert miss made
  refine ⟨final,fun n mem => Ready.more ?_ h.toStore ⟨_,rfl⟩ final⟩
  rcases List.mem_append.mp mem with old | new
  · exact h.ready n old
  · obtain rfl := List.mem_singleton.mp new
    exact input

theorem Branch.name_inj : Function.Injective Branch.name := by
  intro a b
  cases a <;> cases b <;> decide

theorem Branch.node_inj {a b : Branch} {l r l' r' : Atom} :
    a.node l r = b.node l' r' ↔ a = b ∧ l = l' ∧ r = r' := by
  simp [Branch.node,form,Branch.name_inj.eq_iff]

theorem Leaf.node_inj : Function.Injective Leaf.node := by
  intro a b eq
  cases a <;> cases b <;> simp [Leaf.node,form,Intern.number_inj] at *
  all_goals try assumption
  exact List.map_injective_iff.mpr (fun _ _ h => Intern.number_inj.mp h) eq

theorem Branch.not_leaf (k : Branch) (a b : Atom) (l : Leaf) : k.node a b ≠ l.node := by
  cases k <;> cases l <;> simp [Branch.node, Branch.name, Leaf.node, form]

theorem Ready.unique (l : Ready s x v) (r : Ready s x w) : v = w := by
  generalize eq : x = y at r
  cases l <;> cases r <;>
    try first | exact (Branch.not_leaf _ _ _ _ eq).elim
              | exact (Branch.not_leaf _ _ _ _ eq.symm).elim
  all_goals try rfl
  all_goals
    simp [Branch.node_inj,Leaf.node_inj.eq_iff,Intern.number_inj,
      Universe.term_injective.eq_iff,(List.map_injective_iff.mpr Universe.term_injective).eq_iff] at eq
  all_goals grind [Available.unique]

end Terms

end Mettapedia.Validation.Lean.PeTTa
