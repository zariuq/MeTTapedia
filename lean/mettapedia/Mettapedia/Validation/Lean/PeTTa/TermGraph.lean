module

public import Mettapedia.Validation.Lean.PeTTa.NodeOrder

/-!
# Reading the shared graph as a term with binders

The readback forgets identifiers of internal nodes. A local still names
its type in the store, as in the authored program. The graph admits
sharing and non-contiguous allocation. Both the extent of the loose
variables and the identity of readback follow from the table laws.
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

open Intern (Table)

/-- The syntax traversed by an image operation. In particular a type
annotation and value form a pair under the left child of a let. -/
inductive Tree where
  | leaf (l : Leaf)
  | fork (k : Branch) (left right : Tree)

def Leaf.extent : Leaf → Nat
  | .bound i => i + 1
  | _ => 0

def Tree.extent : Tree → Nat
  | .leaf l => l.extent
  | .fork k a b => max a.extent (b.extent - k.under)

/-- Readback in one common table. The two edges of a fork may coincide. -/
inductive Read (ns : List Node) : Nat → Tree → Prop
  | leaf {i : Nat} {l : Leaf} {v : Marks} : Located ns i l.node v → Read ns i (.leaf l)
  | fork {i a b : Nat} {k : Branch} {x y : Tree} {v : Marks} :
      Located ns i (k.node (number a) (number b)) v →
      Read ns a x → Read ns b y → Read ns i (.fork k x y)

variable {p : Program} {s : State} {m : Table} {ns ms : List Node} {f : Atom} {v w : Marks}
  {i a b : Nat} {k : Branch} {l : Leaf} {x y : Tree}

theorem Read.more (h : Read ns i x) (inc : List.IsPrefix ns ms) : Read ms i x := by
  induction h with
  | leaf r => exact .leaf (r.more inc)
  | fork r _ _ lhs rhs => exact .fork (r.more inc) lhs rhs

theorem Read.located (h : Read ns i x) : ∃ f v, Located ns i f v := by
  cases h with
  | leaf r | fork r => exact ⟨_,_,r⟩

theorem Read.unique (left : Read ns i x) (right : Read ns i y) (store : Store p s m ns) :
    x = y := by
  induction left generalizing y with
  | leaf r =>
    cases right with
    | leaf q => rw [Leaf.node_inj (r.unique q store).1]
    | fork q => exact (Branch.not_leaf _ _ _ _ (q.unique r store).1).elim
  | fork r _ _ ia ib =>
    cases right with
    | leaf q => exact (Branch.not_leaf _ _ _ _ (r.unique q store).1).elim
    | fork q al ar =>
      obtain ⟨rfl,ll,rr⟩ := Branch.node_inj.mp (r.unique q store).1
      cases Intern.number_inj.mp ll
      cases Intern.number_inj.mp rr
      rw [ia al,ib ar]

theorem Coherent.at_row (c : Coherent p s m ns) (row : Located ns i f v) : Ready s f v := by
  obtain ⟨n,mem,_,rfl,rfl⟩ := row
  exact c.ready n mem

theorem Ready.leaf_extent (h : Ready s l.node v) : v.bound = l.extent := by
  generalize eq : l.node = node at h
  cases h with
  | branch => exact (Branch.not_leaf _ _ _ _ eq.symm).elim
  | _ => cases Leaf.node_inj eq; rfl

theorem Read.extent (h : Read ns i x) (c : Coherent p s m ns) (row : Located ns i f v) :
    v.bound = x.extent := by
  induction h generalizing f v with
  | leaf q =>
    obtain ⟨rfl,rfl⟩ := row.unique q c.toStore
    exact (c.at_row q).leaf_extent
  | @fork _ a b k x y _ q l r lhs rhs =>
    obtain ⟨fl,vl,left⟩ := l.located
    obtain ⟨fr,vr,right⟩ := r.located
    have same := (c.at_row q).unique
      (.branch k (left.available c.toStore) (right.available c.toStore))
    rw [(row.unique q c.toStore).2,same]
    simp only [Marks.combine, Tree.extent, lhs left, rhs right]

theorem Read.branch (h : Read ns i (.fork k x y)) (c : Coherent p s m ns) :
    ∃ a b v, Located ns i (k.node (number a) (number b)) v ∧
      Read ns a x ∧ Read ns b y ∧ v.bound = (Tree.fork k x y).extent := by
  cases h with
  | fork row left right =>
    exact ⟨_,_,_,row,left,right,(Read.fork row left right).extent c row⟩

/-- Interning is also injective in the opposite direction. -/
theorem Read.shared (lft : Read ns a x) (rgt : Read ns b x) (store : Store p s m ns) :
    a = b := by
  have atMost : ∀ {i j : Nat} {u : Atom} {v w : Marks},
      Located ns i u v → Located ns j u w → i = j := by
    rintro _ _ _ _ _ ⟨n,l,rfl,rfl,_⟩ ⟨r,h,rfl,same,_⟩
    exact (store.agreement (List.prefix_refl _) l h).mpr same.symm
  induction lft generalizing b with
  | leaf l => cases rgt with | leaf r => exact atMost l r
  | fork q _ _ left right =>
    cases rgt with
    | fork r l h =>
      cases left l
      cases right h
      exact atMost q r

end Terms

end Mettapedia.Validation.Lean.PeTTa
