module

public import Mettapedia.OSLF.Framework.ObserverInvolutionQuotient

/-!
# All one-layer presentations from at most two terms

Normalize the children of a representative but keep its outer constructor.
There can be only two results. One is the normal form. The other is an
F node whose child is the toggle of that form. They coincide precisely
when the normal form already starts with F.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Unary

open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts

variable {f c : String} {p q t : Pattern} {xs ys : List Pattern}

/-- The lexical children of a node, with binder bodies still in scope. -/
def children : Pattern → List Pattern
  | .bvar _ | .fvar _ => []
  | .apply _ xs | .collection _ xs _ => xs
  | .lambda _ t | .multiLambda _ _ t => [t]
  | .subst t u => [t,u]

def shallow (f : String) : Pattern → Pattern
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .apply c xs => .apply c (normalList f xs)
  | .lambda a t => .lambda a (normal f t)
  | .multiLambda n as t => .multiLambda n as (normal f t)
  | .subst t u => .subst (normal f t) (normal f u)
  | .collection k xs r => .collection k (normalList f xs) r

theorem children_shallow (f : String) (p : Pattern) :
    children (shallow f p) = (children p).map (normal f) := by
  cases p <;> simp [children,shallow]

@[simp] theorem shallow_wrap (f : String) (p : Pattern) :
    shallow f (wrap f p) = wrap f (normal f p) := rfl

theorem shallow_plain (h : argument f p = none) : shallow f p = normal f p := by
  cases p with
  | apply c xs =>
    rw [shallow,normal,fold_plain]
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => simpa [argument,normalList] using h
      | cons => rfl
  | _ => rfl

theorem fixed_child {p t : Pattern} (fixed : normal f p = p) (h : t ∈ children p) :
    normal f t = t := by
  have same : shallow f p = p := by
    cases a : argument f p with
    | none => exact (shallow_plain a).trans fixed
    | some z =>
      rw [argument_iff.mp a,normal_wrap] at fixed
      have e := congrArg (toggle f) fixed
      rw [(clear _ _).twice,toggle_wrap] at e
      rw [argument_iff.mp a,shallow_wrap,e]
  have mem : t ∈ children (shallow f p) := same.symm ▸ h
  rw [children_shallow] at mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact normal_idempotent _ _

theorem shallow_fixed (fixed : normal f p = p) : shallow f p = p := by
  cases h : argument f p with
  | none => exact (shallow_plain h).trans fixed
  | some z =>
    rw [argument_iff.mp h] at fixed ⊢
    rw [shallow_wrap,fixed_child fixed (t := z) (List.mem_singleton_self _)]

@[simp] theorem normal_shallow (f : String) (p : Pattern) :
    normal f (shallow f p) = normal f p := by
  cases h : argument f p with
  | none => rw [shallow_plain h,normal_idempotent]
  | some z => rw [argument_iff.mp h,shallow_wrap,normal_wrap,normal_wrap,normal_idempotent]

theorem fixed_toggle (fixed : normal f p = p) : normal f (toggle f p) = toggle f p := by
  cases h : argument f p with
  | none => rw [toggle_plain h,normal_wrap,fixed,toggle_plain h]
  | some z =>
    rw [argument_iff.mp h] at fixed ⊢
    rw [toggle_wrap]
    exact fixed_child fixed (List.mem_singleton_self z)

def presentations (f : String) (p : Pattern) : List Pattern :=
  let n := normal f p
  match argument f n with
  | none => [n,wrap f (wrap f n)]
  | some _ => [n]

theorem presentations_length (f : String) (p : Pattern) :
    (presentations f p).length = if (argument f (normal f p)).isSome then 1 else 2 := by
  unfold presentations
  dsimp only
  cases argument f (normal f p) <;> rfl

theorem mem_presentations :
    t ∈ presentations f p ↔ t = normal f p ∨ t = wrap f (toggle f (normal f p)) := by
  unfold presentations
  dsimp only
  cases h : argument f (normal f p) with
  | none => simp [toggle_plain h]
  | some z => simp [argument_iff.mp h]

theorem presentations_nodup (f : String) (p : Pattern) : (presentations f p).Nodup := by
  unfold presentations
  dsimp only
  cases h : argument f (normal f p) with
  | some => simp
  | none =>
    have diff : normal f p ≠ wrap f (wrap f (normal f p)) := by
      intro e
      rw [e,argument_wrap] at h
      cases h
    simp [diff]

theorem presented (h : t ∈ presentations f p) : (theory f).r p t := by
  rcases mem_presentations.mp h with rfl|rfl
  · exact to_normal _ _
  · rw [equivalent_iff,normal_wrap,fixed_toggle (normal_idempotent _ _),(clear _ _).twice]

theorem covered (h : (theory f).r p t) : shallow f t ∈ presentations f p := by
  rw [mem_presentations,sound h]
  cases a : argument f t with
  | none => exact .inl (shallow_plain a)
  | some z =>
    right
    rw [argument_iff.mp a,shallow_wrap,normal_wrap,(clear _ _).twice]

/-- Every possible outer presentation occurs, with the exact child classes. -/
theorem complete : shallow f t ∈ presentations f p ↔ (theory f).r p t :=
  ⟨fun h => equivalent_iff.mpr ((sound (presented h)).trans (normal_shallow _ _)),covered⟩

theorem presentation_fixed (h : t ∈ presentations f p) : shallow f t = t := by
  rcases mem_presentations.mp h with rfl|rfl
  · exact shallow_fixed (normal_idempotent _ _)
  · rw [shallow_wrap,fixed_toggle (normal_idempotent _ _)]

theorem wrapper_iff :
    (theory f).r p (wrap f t) ↔ normal f t = toggle f (normal f p) := by
  rw [equivalent_iff,normal_wrap]
  constructor
  · intro h
    rw [h,(clear _ _).twice]
  · intro h
    rw [h,(clear _ _).twice]

theorem ordinary_iff (other : c ≠ f) :
    (theory f).r p (.apply c xs) ↔ normal f p = .apply c (xs.map (normal f)) := by
  have h : argument f (.apply c xs) = none := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => simp [argument,other]
      | cons => rfl
  rw [equivalent_iff,← shallow_plain h,shallow,list_eq]

end Mettapedia.OSLF.Framework.ObserverExtension.Unary

