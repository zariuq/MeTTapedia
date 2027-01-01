module

public import Mettapedia.OSLF.Framework.ObserverRawRequests

/-!
# Projection after intermediate bundle conversion

Each position may use a different representative of the intermediate
bundle. The ordered products in the structural profile still pin every
answer to the corresponding component class. A packed field is returned
with its binder intact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Raw

open CanonicalBags DerivedContexts

local infix:50 " ≃ₛ " => structural.r

variable {c : String} {i : ℕ} {s : Site} {z : Pattern}

theorem cons_inv (e : .apply c (p :: xs) ≃ₛ q) :
    ∃ t ts, q = .apply c (t :: ts) ∧ p ≃ₛ t ∧ List.Forall₂ structural.r xs ts := by
  obtain ⟨_,rfl,pairs⟩ := app_inv e
  cases pairs with
  | cons h t => exact ⟨_,_,rfl,h,t⟩

theorem one_inv (e : .apply c [p] ≃ₛ q) :
    ∃ t, q = .apply c [t] ∧ p ≃ₛ t := by
  obtain ⟨t,_,rfl,h,tail⟩ := cons_inv e
  cases tail
  exact ⟨_,rfl,h⟩

theorem two_inv (e : .apply c [p,q] ≃ₛ z) :
    ∃ a b, z = .apply c [a,b] ∧ p ≃ₛ a ∧ q ≃ₛ b := by
  obtain ⟨a,_,rfl,h,tail⟩ := cons_inv e
  cases tail with
  | cons d t =>
    cases t
    exact ⟨_,_,rfl,h,d⟩

theorem Move.ordinary (clear : Isolated lang (getLabel c i) (projectionRule c xs.length i))
    (bound : i < xs.length)
    (move : Move base lang ((Instrument.get c i).place .hashBag (.apply (argsLabel c) xs)) p) :
    xs[i] ≃ₛ p := by
  obtain ⟨lhs,rhs,e,step,d⟩ := move
  obtain ⟨u,rfl,h⟩ := one_inv e
  obtain ⟨zs,rfl,pairs⟩ := app_inv h
  have bound' := pairs.length_eq ▸ bound
  rw [pairs.length_eq] at clear
  have read : Delivered base lang c zs i rhs := .inl ⟨clear,step⟩
  rw [read.value bound'] at d
  exact structural.trans (pairs.get bound bound') d

theorem Move.packed (clear : Isolated lang s.take s.projection)
    (bound : s.index < xs.length) (size : s.arity = xs.length)
    (move : Move base lang (get s (.apply (argsLabel s.constructor) xs)) (s.store p)) :
    xs[s.index] ≃ₛ p := by
  obtain ⟨lhs,rhs,e,step,d⟩ := move
  obtain ⟨u,rfl,h⟩ := one_inv e
  obtain ⟨zs,rfl,pairs⟩ := app_inv h
  obtain ⟨v,rfl,result⟩ := one_inv (structural.symm d)
  have read : Delivered base lang s.constructor zs s.index v :=
    .inr ⟨s,rfl,size.trans pairs.length_eq,rfl,clear,step⟩
  have bound' : s.index < zs.length := pairs.length_eq ▸ bound
  rw [read.value bound'] at result
  exact structural.trans (pairs.get bound bound') (structural.symm result)

theorem IsInstrumentBisimulation.projection {R : Pattern → Pattern → Prop}
    (b : IsInstrumentBisimulation base lang R) (ok : Projectable lang c xs.length i)
    (bound : i < xs.length) (bound' : i < ys.length) (len : ys.length = xs.length)
    (h : R (.apply (argsLabel c) xs) (.apply (argsLabel c) ys)) :
    ∃ z, R xs[i] z ∧ ys[i] ≃ₛ z := by
  rcases delivered (base := base) ok bound with ⟨clear,step⟩|⟨s,rfl,size,rfl,clear,step⟩
  · obtain ⟨z,move,related⟩ := b.original h .hashBag (.get c i) (Move.direct step)
    exact ⟨z,related,move.ordinary (len.symm ▸ clear) bound'⟩
  · obtain ⟨z,move,related⟩ := b.packed h s xs[s.index] (Move.direct step)
    exact ⟨z,related,Move.packed clear bound' (size.trans len.symm) move⟩

theorem IsInstrumentBisimulation.constructor {R : Pattern → Pattern → Prop}
    (b : IsInstrumentBisimulation base lang R) (clear : Opening lang .hashBag c xs.length)
    (ok : ∀ i, i < xs.length → Projectable lang c xs.length i)
    (more : ∀ p ∈ xs, ∀ q, R p q → p ≃ₛ q)
    (h : R (.apply c xs) q) : .apply c xs ≃ₛ q := by
  obtain ⟨ys,e,size,bundles⟩ := b.head clear h
  refine structural.trans (structural_laws.constructor_congr c ?_) (structural.symm e)
  apply List.forall₂_of_length_eq_of_get size.symm
  intro i hi hj
  obtain ⟨z,related,d⟩ := b.projection (ok i hi) hi hj size bundles
  exact structural.trans (more _ (List.getElem_mem hi) z related) (structural.symm d)

end Raw

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

