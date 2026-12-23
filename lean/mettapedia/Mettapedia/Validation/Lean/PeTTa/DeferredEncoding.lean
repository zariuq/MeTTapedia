module

public import Mettapedia.Validation.Lean.PeTTa.TelescopeReplacement
public import Mettapedia.Machines.BindingTreeTable

/-!
# PeTTa terms as higher-order binding trees

A shared local is identified by its level and its type reference.
A bound variable has its existing relative index. The left operand
of every branch has arity zero. Only the right operand can bind.
The representation preserves the extent of loose variables exactly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa.Terms.Deferred

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.Delayed
open Mettapedia.Machines.Delayed.BindingTrees.Abstraction (Frame)
open Abstraction (Slot)


abbrev Key := Nat × Nat
abbrev Head := Branch ⊕ Leaf
abbrev E := BindingTrees.Abstraction.Syntax Head Key

def key (v : Slot) : Key := (v.level,v.ty)

def atom : Leaf → E
  | .bound i => .idx i
  | .localAt n ty => BindingTrees.Abstraction.free (n,ty)
  | l => .node (.inl (.inr l)) .nil

def branch (k : Branch) (a b : E) : E :=
  .node (.inl (.inl k)) (.cons 0 a (.cons k.under b .nil))

def encode : Tree → E
  | .leaf l => atom l
  | .fork k a b => branch k (encode a) (encode b)

theorem atom_inj {l r : Leaf} (same : atom l = atom r) : l = r := by
  cases l <;> cases r <;> simp_all [atom,BindingTrees.Abstraction.free]

theorem disjoint (k : Branch) (a b : E) (l : Leaf) : branch k a b ≠ atom l := by
  cases l <;> simp [branch,atom,BindingTrees.Abstraction.free]

theorem injective : Function.Injective encode := by
  intro x
  induction x with
  | leaf l =>
    intro y same
    cases y with
    | leaf r => rw [atom_inj same]
    | fork k a b => exact (disjoint k _ _ l same.symm).elim
  | fork k x y l r =>
    intro z same
    cases z with
    | leaf a => exact (disjoint k _ _ a same).elim
    | fork j a b =>
      simp only [encode,branch,Term.node.injEq,Sum.inl.injEq,Fields.cons.injEq] at same
      exact congrArg₂ (Tree.fork k) (l same.2.2.1) (r same.2.2.2.2.1) |>.trans
        (by rw [same.1])

theorem scope (d : Nat) (x : Tree) :
    Term.supportedAt d (encode x) = true ↔ x.extent ≤ d := by
  induction x generalizing d with
  | leaf l =>
    cases l <;> simp [Tree.extent,Leaf.extent,encode,atom,BindingTrees.Abstraction.free,
      Term.supportedAt,Term.Fields.supportedAt]
  | fork k x y l r =>
    simp [Tree.extent,encode,branch,Term.supportedAt,Term.Fields.supportedAt,l,r]

theorem local_bound {x : Tree} {k : Key}
    (used : BindingTrees.Abstraction.mentions k (encode x)) :
    k.1 < x.localBound := by
  induction x with
  | leaf l =>
    cases l <;> simp [encode,atom,BindingTrees.Abstraction.free,
      BindingTrees.Abstraction.mentions,BindingTrees.Abstraction.mentionsFields] at used
    rw [used]
    exact Nat.lt_succ_self _
  | fork j x y l r =>
    simp [encode,branch,BindingTrees.Abstraction.mentions,
      BindingTrees.Abstraction.mentionsFields] at used
    exact used.elim (fun h => lt_of_lt_of_le (l h) (le_max_left _ _))
      (fun h => lt_of_lt_of_le (r h) (le_max_right _ _))

variable {x : Tree} {d : Nat}

theorem close_one (small : x.extent ≤ d) (n ty : Nat) :
    encode (x.close n ty d) = BindingTrees.Abstraction.close [(n,ty)] d (encode x) := by
  induction x generalizing d with
  | leaf a =>
    cases a with
    | bound i =>
      have lt : i < d := small
      simp [Tree.close,encode,atom,BindingTrees.Abstraction.close,lt]
    | localAt m t =>
      by_cases same : m=n ∧ t=ty <;>
        simp [Tree.close,same,encode,atom,BindingTrees.Abstraction.free,
          BindingTrees.Abstraction.close,BindingTrees.Abstraction.resolve,
          BindingTrees.Abstraction.find]
    | _ => rfl
  | fork k a b l r =>
    rw [Tree.extent,max_le_iff] at small
    rw [Tree.close,encode,l small.1,r (Nat.sub_le_iff_le_add.mp small.2)]
    rfl

theorem extent_close (small : x.extent ≤ d) (n ty : Nat) :
    (x.close n ty d).extent ≤ d + 1 := by
  apply (scope _ _).mp
  rw [close_one small]
  exact (BindingTrees.Abstraction.scope [(n,ty)] d (encode x)).trans ((scope d x).mpr small)

theorem close (small : x.extent ≤ d) (xs : List Slot) :
    encode (Abstraction.close xs d x) =
      BindingTrees.Abstraction.close (xs.map key) d (encode x) := by
  induction xs generalizing x d with
  | nil => exact (BindingTrees.Abstraction.close_empty _ _).symm
  | cons v xs ih =>
    rw [Abstraction.close,ih (extent_close small _ _),close_one small]
    exact (BindingTrees.Abstraction.fuse [key v] (xs.map key) d (encode x)).symm

theorem loose_difference (v : Slot) :
    let t := Tree.leaf (.bound 0)
    encode (Abstraction.close [v] 0 t) ≠ BindingTrees.Abstraction.close [key v] 0 (encode t) :=
  by nofun

end Mettapedia.Validation.Lean.PeTTa.Terms.Deferred

