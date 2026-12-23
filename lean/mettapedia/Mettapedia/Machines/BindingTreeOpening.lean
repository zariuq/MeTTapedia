module

public import Mettapedia.Machines.BindingTreeAbstraction

/-!
# Opening a deferred abstraction

The replacement may itself be open. It is lifted by the field depth,
once. Slots are ordered nearest first. Reopening with the original free
symbols recovers the source, including its ambient indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics

variable {H K : Type} [DecidableEq K]

theorem under_add (d n : Nat) (σ : Nat → Term H) :
    underBinders n (underBinders d σ) = underBinders (d+n) σ := by
  funext i
  rw [underBinders_eq (d+n),underBinders_eq]
  by_cases a : i < n
  · rw [ite_eq_left a,ite_eq_left (by omega)]
  · rw [ite_eq_right a,underBinders_eq]
    by_cases b : i-n < d
    · rw [ite_eq_left b,ite_eq_left (by omega),Term.lift,ite_eq_right (by omega),Nat.sub_add_cancel (by omega)]
    · rw [ite_eq_right b,ite_eq_right (by omega),lift_zero_comp,show i-n-d = i-(d+n) by omega]

mutual
def replaceNames (f : K → Syntax H K) (d : Nat) : Syntax H K → Syntax H K
  | .idx i => .idx i
  | .node (.inr key) .nil => Term.lift 0 d (f key)
  | .node (.inl h) fs => .node (.inl h) (replaceFields f d fs)
  | .node (.inr key) (.cons n b rest) =>
    .node (.inr key) (.cons n (replaceNames f (d+n) b) (replaceFields f d rest))

def replaceFields (f : K → Syntax H K) (d : Nat) : Children H K → Children H K
  | .nil => .nil
  | .cons n body rest => .cons n (replaceNames f (d+n) body) (replaceFields f d rest)
end

def lookup (xs : List K) (ρ : List (Syntax H K)) (key : K) :=
  ((find key xs).bind fun i => ρ[i]?).getD (free key)

theorem resolve_open {xs : List K} {ρ : List (Syntax H K)} (arity : ρ.length = xs.length)
    (key : K) (d : Nat) :
    fill ρ d (resolve xs d key) = Term.lift 0 d (lookup xs ρ key) := by
  rw [resolve,lookup]
  cases hit : find key xs with
  | none => rfl
  | some i =>
    have within : i < ρ.length := arity.symm ▸ (List.getElem?_eq_some_iff.mp (find_slot hit)).1
    rw [fill,Term.substituteMany_idx,underBinders_eq,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    simp [slots,List.getElem?_eq_getElem within]

theorem index_open {xs : List K} {ρ : List (Syntax H K)} (arity : ρ.length = xs.length)
    (i d : Nat) :
    fill ρ d (close xs d (.idx i)) = .idx i := by
  rw [close,fill,Term.substituteMany_idx,underBinders_eq]
  by_cases old : i < d
  · rw [ite_eq_left old,ite_eq_left old]
  · rw [ite_eq_right old,ite_eq_right (by omega),slots,List.getElem?_eq_none (by omega)]
    simp [Term.lift,show i+xs.length-d-ρ.length+d = i by omega]

mutual
theorem open_close {xs : List K} {ρ : List (Syntax H K)} (arity : ρ.length = xs.length)
    (d : Nat) : ∀ t : Syntax H K,
    fill ρ d (close xs d t) = replaceNames (lookup xs ρ) d t
  | .idx i => index_open arity i d
  | .node (.inr key) .nil => resolve_open arity key d
  | .node (.inl op) fs => by
    rw [close,fill,substitute_node,replaceNames,open_closeFields arity d fs]
  | .node (.inr key) (.cons n b rest) => by
    rw [close,fill,substitute_node,substitute_fields_cons,under_add,← fill,
      open_close arity (d+n) b,open_closeFields arity d rest,replaceNames]

theorem open_closeFields {xs : List K} {ρ : List (Syntax H K)} (arity : ρ.length = xs.length)
    (d : Nat) : ∀ fs : Children H K,
    substituteFields (underBinders d (slots ρ)) (closeFields xs d fs) =
      replaceFields (lookup xs ρ) d fs
  | .nil => rfl
  | .cons n b rest => by
    rw [closeFields,substitute_fields_cons,under_add,← fill,
      open_close arity (d+n) b,open_closeFields arity d rest,replaceFields]
end

omit [DecidableEq K] in
mutual
theorem recover (d : Nat) : ∀ t : Syntax H K,
    replaceNames free d t = t
  | .idx _ => rfl
  | .node (.inr _) .nil => rfl
  | .node (.inl op) fs => by rw [replaceNames,recoverFields d fs]
  | .node (.inr key) (.cons n b rest) => by
    rw [replaceNames,recover _ b,recoverFields _ rest]

theorem recoverFields (d : Nat) : ∀ fs : Children H K,
    replaceFields free d fs = fs
  | .nil => rfl
  | .cons n b rest => by rw [replaceFields,recover _ b,recoverFields _ rest]
end

theorem reopen (xs : List K) (d : Nat) (t : Syntax H K) :
    fill (xs.map free) d (close xs d t) = t := by
  have original : lookup xs (xs.map (free (H := H))) = free := by
    funext key
    rw [lookup]
    cases hit : find key xs with
    | none => rfl
    | some i => simp [find_slot hit]
  rw [open_close (List.length_map ..),original,recover]

theorem injective (xs : List K) (d : Nat) :
    Function.Injective (close (H := H) xs d) :=
  Function.LeftInverse.injective (reopen xs d)

theorem read_after_entry [SizeOf H] [SizeOf K] (S : Signature (Sum H K))
    {xs : List K} {as : List (Syntax H K)} (arity : as.length = xs.length)
    (t : Syntax H K) :
    S.language.readback (residual (close xs 0 t) as) =
      replaceNames (lookup xs as.reverse) 0 t := by
  rw [Language.residual_read]
  exact open_close (List.length_reverse.trans arity) 0 t

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction

