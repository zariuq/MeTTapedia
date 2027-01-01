module

public import Mettapedia.OSLF.Framework.ObserverRawProjections

/-!
# A bag member and its residual under conversion

A conversion may permute the request bag, and may independently permute
the reply's residual. The chosen occurrence still belongs to the source
class with exactly that residual. Empty bags use only the closed-spine
barb and the absence of a possible response.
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

variable {sort : String}

theorem Move.peel (clear : Isolated lang (Bag.select sort) (Bag.rule sort))
    (move : Move base lang (select sort (bag xs)) (pair sort p q)) :
    ∃ ys, bag ys ≃ₛ q ∧ bag (p :: ys) ≃ₛ bag xs := by
  obtain ⟨lhs,rhs,e,step,d⟩ := move
  obtain ⟨u,rfl,h⟩ := one_inv e
  obtain ⟨zs,rfl,_⟩ := bag_inv h
  obtain ⟨i,hi,rfl⟩ := (Bag.step_iff clear zs _).mp step
  obtain ⟨_,_,eq,x,y⟩ := two_inv d
  cases eq
  have reassemble := structural_laws.permutation (List.getElem_cons_eraseIdx_perm hi)
  exact ⟨_,y,structural.trans
    (structural_laws.member_congr (structural.symm x) (structural.refl _))
    (structural.trans reassemble (structural.symm h))⟩

theorem Move.first (clear : Isolated lang (Bag.select sort) (Bag.rule sort)) :
    Move base lang (select sort (bag (p :: xs))) (pair sort p (bag xs)) :=
  .direct ((Bag.step_iff clear (p :: xs) _).mpr ⟨0,by simp,rfl⟩)

theorem Move.empty (clear : Isolated lang (Bag.select sort) (Bag.rule sort)) :
    ¬ Move base lang (select sort (bag [])) (pair sort p q) := by
  intro move
  obtain ⟨ys,_,e⟩ := Move.peel clear move
  have len := (structural_bag.mp e).length_eq
  simp at len

namespace IsInstrumentBisimulation

variable {R : Pattern → Pattern → Prop}

theorem empty (b : IsInstrumentBisimulation base lang R)
    (clear : Isolated lang (Bag.select sort) (Bag.rule sort))
    (h : R (bag []) q) : bag [] ≃ₛ q := by
  obtain ⟨ys,rfl⟩ := b.barbs h .closedBag ⟨_,rfl⟩
  cases ys with
  | nil => exact structural.refl _
  | cons a rest =>
    obtain ⟨_,_,move,_⟩ := b.peel (b.flip h) sort a (bag rest) (Move.first clear)
    exact (Move.empty clear move).elim

theorem cons (b : IsInstrumentBisimulation base lang R)
    (clear : Isolated lang (Bag.select sort) (Bag.rule sort))
    (head : ∀ t, R p t → p ≃ₛ t)
    (tail : ∀ t, R (bag xs) t → bag xs ≃ₛ t)
    (h : R (bag (p :: xs)) q) : bag (p :: xs) ≃ₛ q := by
  obtain ⟨ys,rfl⟩ := b.barbs h .closedBag ⟨_,rfl⟩
  obtain ⟨x,y,move,left,right⟩ := b.peel h sort p (bag xs) (Move.first clear)
  obtain ⟨rest,eq,reassemble⟩ := Move.peel clear move
  exact structural.trans (structural_laws.member_congr (head _ left)
    (structural.trans (tail _ right) (structural.symm eq))) reassemble

end IsInstrumentBisimulation

end Raw

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

