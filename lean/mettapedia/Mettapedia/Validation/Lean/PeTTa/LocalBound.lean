module

public import Mettapedia.Validation.Lean.PeTTa.ImageMeaning

/-!
# Why a local substitution can skip a whole node

The marks store one past the highest local level of a subtree.
A local is a leaf of a traversal. Its registered type stays outside
the traversal even if that type was built using other locals.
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

variable {p : Program} {s : State} {h : Heap} {law : ImageLaw} {f : Atom} {v : Marks}
  {l : Leaf} {x : Tree} {i n ty : Nat}

theorem Ready.leaf_bound (h : Ready s l.node v) : v.locals = l.localBound := by
  generalize eq : l.node = node at h
  cases h with
  | branch => exact (Branch.not_leaf _ _ _ _ eq.symm).elim
  | _ => cases Leaf.node_inj eq; rfl

theorem Read.localBound {m : Intern.Table} {ns : List Node} (h : Read ns i x)
    (c : Coherent p s m ns) (row : Located ns i f v) : v.locals = x.localBound := by
  induction h generalizing f v with
  | leaf q =>
    obtain ⟨rfl,rfl⟩ := row.unique q c.toStore
    exact (c.at_row q).leaf_bound
  | @fork _ a b k x y _ q l r lhs rhs =>
    obtain ⟨fl,vl,left⟩ := l.located
    obtain ⟨fr,vr,right⟩ := r.located
    have same := (c.at_row q).unique
      (.branch k (left.available c.toStore) (right.available c.toStore))
    rw [(row.unique q c.toStore).2,same]
    simp only [Marks.combine, Tree.localBound, lhs left, rhs right]

theorem Tree.close_skip (low : x.localBound ≤ n) (ty depth : Nat) :
    x.close n ty depth = x := by
  induction x generalizing depth with
  | leaf l =>
    cases l <;> try rfl
    rename_i m t
    have diff : m ≠ n := Nat.ne_of_lt low
    simp [Tree.close,diff]
  | fork k a b l r =>
    rw [Tree.localBound,max_le_iff] at low
    rw [Tree.close,l low.1,r low.2]

theorem Tree.close_local (n ty depth : Nat) :
    (Tree.leaf (.localAt n ty)).close n ty depth = .leaf (.bound depth) := by
  simp [Tree.close]

theorem Tree.close_other_type (other : i ≠ ty) (depth : Nat) :
    (Tree.leaf (.localAt n i)).close n ty depth = .leaf (.localAt n i) := by
  simp [Tree.close,other]

theorem Tree.put_skip {floor : Int} (low : (x.localBound : Int) ≤ floor) (xs ys : List Tree) :
    x.put floor xs ys = x := by
  cases x <;> rw [Tree.put] <;> exact ite_eq_left low

theorem Tree.put_closed (x y : Tree) :
    x.put (-1) [x] [y] = y := by
  have large : ¬ (x.localBound : Int) ≤ -1 := by omega
  have hit : atPlace x [x] [y] = some y := by rw [atPlace,ite_eq_left rfl]
  cases x <;> rw [Tree.put] <;> split
  all_goals first | contradiction | rw [hit]; rfl

end Terms

end Mettapedia.Validation.Lean.PeTTa
