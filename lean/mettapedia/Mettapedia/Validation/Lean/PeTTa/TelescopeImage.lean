module

public import Mettapedia.Validation.Lean.PeTTa.ClosingSound
public import Mettapedia.Validation.Lean.PeTTa.PutTraverse

/-!
# Closing a telescope and supplying its arguments

The two computations run in opposite orders. Close the most recent
local first, increasing the depth at each abstraction. A simultaneous
lookup recovers precisely the arguments supplied on reopening. Only
locals at or above the chosen cutoff can be replaced.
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

namespace Abstraction

structure Slot where
  level : Nat
  id : Nat
  ty : Nat

def Slot.tree (x : Slot) := Tree.leaf (.localAt x.level x.ty)
def Slot.ref (x : Slot) := (x.id,x.tree)
def Slot.entry (x : Slot) : Scope.Free := ⟨x.level,x.id⟩

def close : List Slot → Nat → Tree → Tree
  | [], _, x => x
  | v::vs, d, x => close vs (d+1) (x.close v.level v.ty d)

variable {xs : List Slot} {ys : List Tree} {d m i n t : Nat} {x : Tree}

theorem close_fork (xs : List Slot) (d : Nat) (k : Branch) (a b : Tree) :
    close xs d (.fork k a b) =
      .fork k (close xs d a) (close xs (d+k.under) b) := by
  induction xs generalizing a b d with
  | nil => rfl
  | cons v xs ih =>
    rw [close,Tree.close,ih,close,close,show d+1+k.under = d+k.under+1 by omega]

theorem close_bound (xs : List Slot) (d i : Nat) :
    close xs d (.leaf (.bound i)) = .leaf (.bound i) := by
  induction xs generalizing d with
  | nil => rfl
  | cons v xs ih => exact ih _

theorem close_skip (low : x.localBound ≤ m) (high : ∀ v ∈ xs, m ≤ v.level) (d : Nat) :
    close xs d x = x := by
  induction xs generalizing d with
  | nil => rfl
  | cons v xs ih =>
    rw [close,Tree.close_skip (le_trans low (high _ List.mem_cons_self))]
    exact ih (fun _ hv => high _ (.tail _ hv)) _

private theorem local_image (length : ys.length = xs.length) (n t d : Nat) (earlier : List Tree) :
    (close xs (d+earlier.length) (.leaf (.localAt n t))).opened (earlier ++ ys) d =
      some ((atPlace (.leaf (.localAt n t)) (xs.map Slot.tree) ys).getD (.leaf (.localAt n t))) := by
  induction xs generalizing earlier ys with
  | nil => cases ys <;> rfl
  | cons v xs ih =>
    cases ys with
    | nil => simp at length
    | cons y ys =>
      have len : ys.length = xs.length := Nat.succ.inj length
      rw [close,Tree.close,List.map_cons,atPlace]
      by_cases same : n = v.level ∧ t = v.ty
      · obtain ⟨rfl,rfl⟩ := same
        rw [ite_eq_left ⟨rfl,rfl⟩,ite_eq_left (by rfl),close_bound,Tree.opened,
          ite_eq_right (by omega),Nat.add_sub_cancel_left,
          List.getElem?_append_right le_rfl,Nat.sub_self]
        rfl
      · have diff : Tree.leaf (.localAt n t) ≠ v.tree := by
          simpa [Slot.tree] using same
        rw [ite_eq_right same,ite_eq_right diff]
        simpa [List.append_assoc,Nat.add_assoc] using ih len (earlier ++ [y])

private theorem fork_put (xs : List Slot) (m : Nat) (ys : List Tree) (k : Branch) (a b : Tree) :
    (Tree.fork k a b).put m (xs.map Slot.tree) ys =
      .fork k (a.put m (xs.map Slot.tree) ys) (b.put m (xs.map Slot.tree) ys) := by
  have absent : atPlace (.fork k a b) (xs.map Slot.tree) ys = none := by
    induction xs generalizing ys with
    | nil => cases ys <;> rfl
    | cons v xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        rw [List.map_cons,atPlace,ite_eq_right (by simp [Slot.tree]),ih]
  rw [Tree.put]
  split
  · rename_i low
    have parts : a.localBound ≤ m ∧ b.localBound ≤ m := by
      simpa only [Int.ofNat_le,Tree.localBound,max_le_iff] using low
    rw [Tree.put_skip (Int.ofNat_le.mpr parts.1),Tree.put_skip (Int.ofNat_le.mpr parts.2)]
  · rw [absent]; rfl

theorem close_open (high : ∀ v ∈ xs, m ≤ v.level) (length : ys.length = xs.length)
    (closed : x.extent ≤ d) :
    (close xs d x).opened ys d = some (x.put m (xs.map Slot.tree) ys) := by
  induction x generalizing d with
  | fork k a b l r =>
    rw [Tree.extent,max_le_iff] at closed
    have bound := Nat.sub_le_iff_le_add.mp closed.2
    rw [close_fork,Tree.opened,l closed.1,r bound,fork_put]
    rfl
  | leaf l =>
    by_cases small : (Tree.leaf l).localBound ≤ m
    · rw [close_skip small high,Tree.opened_skip closed,Tree.put_skip (Int.ofNat_le.mpr small)]
    cases l with
    | localAt n t =>
      rw [Tree.localBound] at small
      rw [Tree.put,ite_eq_right (mt Int.ofNat_le.mp small)]
      exact local_image length n t d []
    | _ => exact (small (Nat.zero_le _)).elim

end Abstraction

end Terms

end Mettapedia.Validation.Lean.PeTTa

