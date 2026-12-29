module

public import Mettapedia.OSLF.MeTTaIL.DerivedContexts

/-!
# One isolated unary involution

Fix a label and the single equation F(F(x)) = x at its unary occurrences.
All other syntax is free, including binder spelling and the order of
collection entries. We work on the entire pattern language; an occurrence
at another arity is an ordinary node. No equation moves a level through
a binder. The normalizer nevertheless descends under every binder.

A normal term can have one outer occurrence of F. A second such
occurrence cancels it. This toggle is an involution only on terms
without a double occurrence at the root.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Unary

open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts

variable {f c : String} {p q t : Pattern} {xs ys : List Pattern}

def wrap (f : String) (p : Pattern) := Pattern.apply f [p]

def argument (f : String) : Pattern → Option Pattern
  | .apply c [p] => if c = f then some p else none
  | _ => none

@[simp] theorem argument_wrap (f : String) (p : Pattern) :
    argument f (wrap f p) = some p := by simp [argument,wrap]

theorem argument_iff : argument f p = some t ↔ p = wrap f t := by
  constructor
  · intro h
    unfold argument at h
    split at h
    · split at h
      · cases h; subst_vars; rfl
      · cases h
    · cases h
  · rintro rfl; exact argument_wrap _ _

def toggle (f : String) (p : Pattern) : Pattern := (argument f p).getD (wrap f p)

@[simp] theorem toggle_wrap (f : String) (p : Pattern) : toggle f (wrap f p) = p := by
  simp [toggle]

theorem toggle_plain (h : argument f p = none) : toggle f p = wrap f p := by
  simp [toggle,h]

theorem wrap_ne (f : String) (p : Pattern) : wrap f p ≠ p := by
  intro e
  have bigger : sizeOf p < sizeOf (wrap f p) := by simp [wrap]; omega
  rw [e] at bigger
  exact Nat.lt_irrefl _ bigger

theorem toggle_ne (f : String) (p : Pattern) : toggle f p ≠ p := by
  cases h : argument f p with
  | none => rw [toggle_plain h]; exact wrap_ne _ _
  | some t =>
    rw [argument_iff.mp h,toggle_wrap]
    exact (wrap_ne _ _).symm

def Clear (f : String) (p : Pattern) : Prop :=
  ∀ t, argument f p = some t → argument f t = none

theorem Clear.plain (h : argument f p = none) : Clear f p := by
  intro t arg
  rw [h] at arg
  cases arg

theorem Clear.toggled (ok : Clear f p) : Clear f (toggle f p) := by
  cases h : argument f p with
  | none =>
    rw [toggle_plain h]
    intro t arg
    rw [argument_wrap] at arg
    cases arg
    exact h
  | some t =>
    have inner := ok t h
    rw [argument_iff.mp h,toggle_wrap]
    exact .plain inner

theorem Clear.twice (ok : Clear f p) : toggle f (toggle f p) = p := by
  cases h : argument f p with
  | none => rw [toggle_plain h,toggle_wrap]
  | some t =>
    have inner := ok t h
    rw [argument_iff.mp h,toggle_wrap,toggle_plain inner]

def foldRoot (f : String) (p : Pattern) : Pattern :=
  match argument f p with
  | none => p
  | some t => toggle f t

theorem fold_plain (h : argument f p = none) : foldRoot f p = p := by
  simp [foldRoot,h]

@[simp] theorem fold_wrap (f : String) (p : Pattern) :
    foldRoot f (wrap f p) = toggle f p := by simp [foldRoot]

mutual
  def normal (f : String) : Pattern → Pattern
    | .bvar n => .bvar n
    | .fvar x => .fvar x
    | .apply c xs => foldRoot f (.apply c (normalList f xs))
    | .lambda a t => .lambda a (normal f t)
    | .multiLambda n as t => .multiLambda n as (normal f t)
    | .subst t u => .subst (normal f t) (normal f u)
    | .collection kind xs rest => .collection kind (normalList f xs) rest
  termination_by structural t => t

  def normalList (f : String) : List Pattern → List Pattern
    | [] => []
    | x :: xs => normal f x :: normalList f xs
  termination_by structural xs => xs
end

@[simp] theorem list_eq (f : String) (xs : List Pattern) :
    normalList f xs = xs.map (normal f) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [normalList,List.map_cons,ih]

@[simp] theorem normal_wrap (f : String) (p : Pattern) :
    normal f (wrap f p) = toggle f (normal f p) :=
  fold_wrap _ _

theorem clear (f : String) (p : Pattern) : Clear f (normal f p) := by
  induction p using Pattern.inductionOn with
  | happly c xs ih =>
    rw [normal,list_eq]
    cases h : argument f (.apply c (xs.map (normal f))) with
    | none => rw [fold_plain h]; exact .plain h
    | some t =>
      have e := argument_iff.mp h
      have mem : t ∈ xs.map (normal f) := (Pattern.apply.inj e).2.symm ▸ (List.mem_singleton_self t)
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      rw [e,fold_wrap]
      exact (ih x hx).toggled
  | _ => exact .plain rfl

theorem normal_twice (f : String) (p : Pattern) :
    normal f (wrap f (wrap f p)) = normal f p := by
  rw [normal_wrap,normal_wrap,(clear f p).twice]

theorem normal_distinct (f : String) (p : Pattern) :
    normal f (wrap f p) ≠ normal f p := by rw [normal_wrap]; exact toggle_ne _ _

end Mettapedia.OSLF.Framework.ObserverExtension.Unary

