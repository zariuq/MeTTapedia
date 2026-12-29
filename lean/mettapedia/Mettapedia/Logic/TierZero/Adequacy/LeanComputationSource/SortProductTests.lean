module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortRelation

/-!
# Observing the components of a dependent product

A function tests its application at each row of a finite graph.
A product makes the same requests of its open codomain. The two
uses share weakening, rank transport and composition of rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice

namespace SortObservation

variable {P Q P' Q' : Expr → Expr → Prop} {x y z a b : Expr}

theorem Products.change (left : Same x a) (right : Same y b) (p : Products P Q x y) :
    Products P Q a b := by
  rcases p with ⟨hl,hr⟩ | ⟨_,_,_,_,hl,hr,u,v⟩
  · exact .inl ⟨left.silent.mp hl,right.silent.mp hr⟩
  exact .inr ⟨_,_,_,_,(left _ _).mp hl,(right _ _).mp hr,u,v⟩

theorem Products.map (dom : ∀ ⦃x y⦄, P x y → P' x y) (body : ∀ ⦃x y⦄, Q x y → Q' x y)
    (p : Products P Q x y) : Products P' Q' x y := by
  rcases p with silent | ⟨_,_,_,_,hl,hr,u,v⟩
  · exact .inl silent
  exact .inr ⟨_,_,_,_,hl,hr,dom u,body v⟩

theorem Products.symm (dom : ∀ ⦃x y⦄, P x y → P y x) (body : ∀ ⦃x y⦄, Q x y → Q y x)
    (p : Products P Q x y) : Products P Q y x := by
  rcases p with silent | ⟨_,_,_,_,hl,hr,u,v⟩
  · exact .inl silent.symm
  exact .inr ⟨_,_,_,_,hr,hl,dom u,body v⟩

theorem Products.trans (dom : ∀ ⦃x y z⦄, P x y → P y z → P x z)
    (body : ∀ ⦃x y z⦄, Q x y → Q y z → Q x z)
    (p : Products P Q x y) (q : Products P Q y z) : Products P Q x z := by
  rcases p with ⟨a,b⟩ | ⟨_,_,_,_,a,b,u,v⟩ <;> rcases q with ⟨c,d⟩ | ⟨_,_,_,_,c,d,w,r⟩
  · exact .inl ⟨a,d⟩
  · exact (b _ c).elim
  · exact (c _ b).elim
  cases b.determinate c
  exact .inr ⟨_,_,_,_,a,d,dom u w,body v r⟩

theorem Products.opened {A B C D : Expr}
    (p : Products P Q (.forallE A B) (.forallE C D)) : P A C ∧ Q B D := by
  rcases p with ⟨none,_⟩ | ⟨_,_,_,_,a,b,u,v⟩
  · exact (none _ .product).elim
  cases a
  cases b
  exact ⟨u,v⟩

variable {n j : Nat} {T : Shape n → Expr → Expr → Prop} {S : Shape j → Expr → Expr → Prop}
  {F G H : Expr → Expr} {g h : ShapeFun n}

theorem Rows.symm (reverse : ∀ ⦃m x y⦄, T m x y → T m y x) (p : Rows T g F G) :
    Rows T g G F :=
  fun i o member _ _ input => reverse (p i o member (reverse input))

theorem Rows.trans (compose : ∀ ⦃m x y z⦄, T m x y → T m y z → T m x z)
    (reverse : ∀ ⦃m x y⦄, T m x y → T m y x)
    (p : Rows T g F G) (q : Rows T g G H) : Rows T g F H :=
  fun i o member _ _ input =>
    compose (p i o member (compose input (reverse input))) (q i o member input)

theorem Rows.lower (decrease : ∀ ⦃m r x y⦄, m ≤ r → T r x y → T m x y)
    (le : g ≤ h) (p : Rows T h F G) : Rows T g F G := by
  intro i o member a b input
  obtain ⟨i',o',there,smaller,larger⟩ := ShapeFun.LE.iff.mp le i o member
  exact decrease larger (p i' o' there (decrease smaller input))

theorem Rows.lift (same : ∀ ⦃m x y⦄, S (Shape.lift j m) x y ↔ T m x y) :
    Rows S (ShapeFun.lift (Shape.lift j) g) F G ↔ Rows T g F G := by
  constructor
  · intro seen i o member a b input
    have here : (i.lift j,o.lift j) ∈ ShapeFun.lift (Shape.lift j) g :=
      List.mem_map.mpr ⟨(i,o),member,rfl⟩
    exact same.mp (seen _ _ here (same.mpr input))
  · intro seen i o member a b input
    obtain ⟨⟨old,new⟩,used,eq⟩ := List.mem_map.mp member
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact same.mpr (seen old new used (same.mp input))

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
