module

public import Mettapedia.Validation.Lean.PeTTa.DeferredEncoding

/-!
# Partial opening and deferred abstraction agree on PeTTa images

The authored operation can lack an argument. Supplied arguments
also need to have no loose indices before insertion below binders.
These two conditions have different jobs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa.Terms.Deferred

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.Delayed
open Mettapedia.Machines.Delayed.BindingTrees.Abstraction (Frame)
open Abstraction (Slot)

open ScopedApplication
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

variable {x y : Tree} {d : Nat} {ys : List Tree} {xs : List Slot}

theorem opens (x : Tree) (d : Nat) (ys : List Tree) :
    (x.opened ys d).isSome = true ↔ x.extent ≤ d + ys.length := by
  induction x generalizing d with
  | leaf l =>
    cases l with
    | bound i =>
      rw [Tree.opened,Tree.extent,Leaf.extent]
      split
      · simp; omega
      · by_cases inside : i-d < ys.length
        · rw [List.getElem?_eq_getElem inside]; simp; omega
        · rw [List.getElem?_eq_none (by omega)];simp;omega
    | _ => simp [Tree.opened,Tree.extent,Leaf.extent]
  | fork k a b l r =>
    have left := l d
    have right := r (d+k.under)
    rw [Tree.opened,Tree.extent,max_le_iff,Nat.sub_le_iff_le_add,
      show d+ys.length+k.under=d+k.under+ys.length by omega,← left,← right]
    cases a.opened ys d <;> cases b.opened ys (d+k.under) <;> simp

def ReadyArgs (ys : List Tree) : Prop := ∀ y ∈ ys, y.extent ≤ 0

theorem fill_branch (ys : List Tree) (d : Nat) (k : Branch) (a b : Tree) :
    BindingTrees.fill (ys.map encode) d (encode (.fork k a b)) =
      branch k (BindingTrees.fill (ys.map encode) d (encode a))
        (BindingTrees.fill (ys.map encode) (d+k.under) (encode b)) := by
  simp only [BindingTrees.fill,encode,branch,substitute_node,substitute_fields_cons,
    substitute_fields_nil,BindingTrees.Abstraction.under_add,Nat.add_zero]

theorem opened (ready : ReadyArgs ys) (result : x.opened ys d = some y) :
    encode y = BindingTrees.fill (ys.map encode) d (encode x) := by
  induction x generalizing d y with
  | leaf l =>
    cases l with
    | bound i =>
      rw [Tree.opened] at result
      rw [encode,atom,BindingTrees.fill,Term.substituteMany_idx,underBinders_eq]
      split at result
      · rename_i keep
        cases result
        rw [ite_eq_left keep]
        rfl
      · rename_i replace
        rw [ite_eq_right replace,BindingTrees.slots,List.getElem?_map,result]
        exact (Term.lift_of_supported 0 d (encode y)
          ((scope _ _).mpr (ready y (List.mem_of_getElem? result)))).symm
    | _ => cases result; rfl
  | fork k a b l r =>
    rw [Tree.opened] at result
    cases ea : a.opened ys d <;> cases eb : b.opened ys (d+k.under) <;>
      simp only [ea,eb,Option.bind_eq_bind,Option.bind,Option.pure_def] at result
    all_goals try contradiction
    cases result
    rw [fill_branch,encode,l ea,r eb]

theorem filled {m : Nat} (high : ∀ v ∈ xs, m ≤ v.level) (length : ys.length = xs.length)
    (small : x.extent ≤ d) (ready : ReadyArgs ys) :
    encode (x.put m (xs.map Slot.tree) ys) =
      BindingTrees.Abstraction.replaceNames
        (BindingTrees.Abstraction.lookup (xs.map key) (ys.map encode)) d (encode x) := by
  rw [opened ready (Abstraction.close_open high length small),close small,
    BindingTrees.Abstraction.open_close (by simpa using length :
      (ys.map encode).length = (xs.map key).length)]

theorem opened_reclosed (input : x.extent ≤ d + xs.length)
    (distinct : (xs.map key).Nodup) (fresh : ∀ v ∈ xs, x.localBound ≤ v.level)
    (result : x.opened (xs.map Slot.tree) d = some y) :
    Abstraction.close xs d y = x ∧ y.extent ≤ d := by
  have ready : ReadyArgs (xs.map Slot.tree) := by
    intro z member
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
    exact Nat.le_refl _
  have enc := opened ready result
  have maps : (xs.map Slot.tree).map encode =
      (xs.map key).map (BindingTrees.Abstraction.free (H := Head)) := by
    rw [List.map_map,List.map_map];rfl
  rw [maps] at enc
  have avoid : ∀ k ∈ xs.map key, BindingTrees.Abstraction.mentions k (encode x) = false := by
    intro k hit
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp hit
    apply Bool.eq_false_iff.mpr
    intro used
    exact Nat.not_lt_of_ge (fresh _ h) (local_bound used)
  have reopen := BindingTrees.Abstraction.reclose distinct avoid d
  rw [← enc] at reopen
  have small : y.extent ≤ d := by
    have sc := (scope _ _).mpr input
    rw [← reopen,← List.length_map (f := key) (as := xs),
      BindingTrees.Abstraction.scope] at sc
    exact (scope _ _).mp sc
  exact ⟨injective ((close small xs).trans reopen),small⟩

theorem missing : (Tree.leaf (.bound 1)).opened [.leaf (.nat 2)] 0 = none := rfl

theorem loose_argument :
    let b := Tree.fork .lam (.leaf (.nat 0)) (.leaf (.bound 1))
    let arg := Tree.leaf (.bound 0)
    let captured := Tree.fork .lam (.leaf (.nat 0)) arg
    b.opened [arg] 0 = some captured ∧
      encode captured ≠ BindingTrees.fill [encode arg] 0 (encode b) :=
  ⟨rfl,nofun⟩

end Mettapedia.Validation.Lean.PeTTa.Terms.Deferred

