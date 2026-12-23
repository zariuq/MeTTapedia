module

public import Mettapedia.Machines.BindingTreeSupport

/-!
# Deferred abstraction of free names in a binding tree

A free name is a nullary symbol from a separate summand of the
signature. It may carry a type as part of its identity. The nearest
binder wins. Other fields keep their declared binding arities.

Inserting a frame moves the surrounding free indices outwards.
This makes adjoining frames compositional even on open trees.
Closing an ordinary term supported by the current depth needs no
such movement.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics

variable {H K : Type} [DecidableEq K]

abbrev Syntax (H K : Type) := Term (Sum H K)
abbrev Children (H K : Type) := Fields (Sum H K)

def free (key : K) : Syntax H K := .node (.inr key) .nil

def find (key : K) : List K → Option Nat
  | [] => none
  | k::more => if key = k then some 0 else (find key more).map Nat.succ

theorem find_slot {key : K} {xs : List K} {i : Nat} (hit : find key xs = some i) :
    xs[i]? = some key := by
  induction xs generalizing i with
  | nil => contradiction
  | cons k ks ih =>
    rw [find] at hit
    split at hit
    · rename_i eq
      cases hit
      rw [eq]
      rfl
    · obtain ⟨j,h,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ih h

theorem find_append (key : K) (xs ys : List K) :
    find key (xs ++ ys) =
      (find key xs).orElse fun _ => (find key ys).map (xs.length + ·) := by
  induction xs with
  | nil => simp [find]
  | cons k ks ih =>
    by_cases same : key = k
    · simp [find,same]
    · cases p : find key ks <;> cases q : find key ys <;>
        simp [find,same,ih,p,q]
      omega

def resolve (xs : List K) (d : Nat) (key : K) : Syntax H K :=
  match find key xs with
  | none => free key
  | some i => .idx (d+i)

mutual
def close (xs : List K) (d : Nat) : Syntax H K → Syntax H K
  | .idx i => .idx (if i < d then i else i+xs.length)
  | .node (.inr key) .nil => resolve xs d key
  | .node (.inl h) fs => .node (.inl h) (closeFields xs d fs)
  | .node (.inr key) (.cons n b rest) =>
    .node (.inr key) (.cons n (close xs (d+n) b) (closeFields xs d rest))

def closeFields (xs : List K) (d : Nat) : Children H K → Children H K
  | .nil => .nil
  | .cons n body rest => .cons n (close xs (d+n) body) (closeFields xs d rest)
end

theorem resolve_fuse (xs ys : List K) (d : Nat) (key : K) :
    resolve (H := H) (xs ++ ys) d key = close ys (d+xs.length) (resolve xs d key) := by
  rw [resolve,resolve,find_append]
  cases hit : find key xs with
  | none =>
    cases found : find key ys <;> simp [free,close,resolve,found,Nat.add_assoc]
  | some i =>
    have within := (List.getElem?_eq_some_iff.mp (find_slot hit)).1
    simp [close,show d+i < d+xs.length by omega]

mutual
theorem fuse (xs ys : List K) (d : Nat) : ∀ t : Syntax H K,
    close (xs ++ ys) d t = close ys (d+xs.length) (close xs d t)
  | .idx i => by
    simp only [close,List.length_append]
    congr 1
    split_ifs <;> omega
  | .node (.inr key) .nil => resolve_fuse xs ys d key
  | .node (.inl op) fs => by
    rw [close,close,close,fuseFields xs ys d fs]
  | .node (.inr key) (.cons n body rest) => by
    simp only [close,fuse xs ys (d+n) body,fuseFields xs ys d rest,
      show d+n+xs.length = d+xs.length+n by omega]

theorem fuseFields (xs ys : List K) (d : Nat) : ∀ fs : Children H K,
    closeFields (xs ++ ys) d fs = closeFields ys (d+xs.length) (closeFields xs d fs)
  | .nil => rfl
  | .cons n body rest => by
    simp only [closeFields,fuse xs ys (d+n) body,fuseFields xs ys d rest,
      show d+n+xs.length = d+xs.length+n by omega]
end

mutual
theorem close_empty (d : Nat) : ∀ t : Syntax H K, close [] d t = t
  | .idx _ => by simp [close]
  | .node (.inr _) .nil => rfl
  | .node (.inl _) fs => by rw [close,closeFields_empty d fs]
  | .node (.inr _) (.cons n b rest) => by
    rw [close,close_empty _ b,closeFields_empty _ rest]

theorem closeFields_empty (d : Nat) : ∀ fs : Children H K, closeFields [] d fs = fs
  | .nil => rfl
  | .cons n b rest => by rw [closeFields,close_empty _ b,closeFields_empty _ rest]
end

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction
