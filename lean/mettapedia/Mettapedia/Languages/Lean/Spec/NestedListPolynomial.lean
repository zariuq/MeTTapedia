module

public import Mettapedia.Languages.Lean.Spec.NestedPolynomial
public import Mettapedia.TypeTheory.IndexedPolynomialListExpansion
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Tactic.FinCases

/-!
# An ordinary expansion of list-valued constructor fields

A field of a public constructor points either to another public family
or to the list of one. In the complete list presentation there is one
helper per public family, in any discovery order. Its nil and cons
constructors must have exactly the stated positions. This is a fragment
of the general reading in `NestedPolynomial`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Polynomial

open Mettapedia.TypeTheory
open IndexedPolynomial

/-- Each table has its own numbering. In particular a mutual block
can discover the lists in the opposite order to its public families. -/
def numbering {I J : Type} {n m : Nat} (publicOrder : I ≃ Fin n) (helperOrder : J ≃ Fin m) :
    (I ⊕ J) ≃ Fin (n+m) :=
  (Equiv.sumCongr publicOrder helperOrder).trans finSumFinEquiv

namespace Lists

open _root_.CategoryTheory
open ListExpansion

variable {K : Type}

abbrev Source (K : Type) := K → List (List (K ⊕ K))

variable (src : Source K)

def base : IndexedPolynomial Unit (fun _ => K) where
  Shape _ k := Fin (src k).length
  Position {_ k} shape := Fin ((src k).get shape).length
  next {_ k} shape pos := Sum.elim id id (((src k).get shape).get pos)

def selected : Fields (base src) :=
  fun _ k s p => (((src k).get s).get p).isRight

/-- A direct field targets the public row and a list targets the
corresponding helper. Nil has no fields. Cons has a head and a tail. -/
def expanded : Diagram (K ⊕ K)
  | .inl k => src k
  | .inr k => [[],[.inl k,.inr k]]

abbrev ordinary := signature (expanded src)
abbrev mutualBlock := block (base src) (selected src)
abbrev composed := composite (base src) (selected src)

def tag : Tag.{0} ≃ Fin 2 where
  toFun | .nil => 0 | .cons => 1
  invFun i := if i.val = 0 then .nil else .cons
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

def consSlot : Slot (.cons : Tag.{0}) ≃ Fin 2 where
  toFun | .head => 0 | .tail => 1
  invFun i := if i.val = 0 then .head else .tail
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

def shapes : ∀ i, (mutualBlock src).Shape () i ≃ (ordinary src).Shape () i
  | .inl _ => Equiv.refl _
  | .inr _ => tag

def positions : ∀ {i} (s : (mutualBlock src).Shape () i),
    (mutualBlock src).Position s ≃ (ordinary src).Position (shapes src i s)
  | .inl _, _ => Equiv.refl _
  | .inr _, .nil =>
    { toFun := fun p => nomatch (p : Slot .nil)
      invFun := fun p => Fin.elim0 p
      left_inv := fun p => nomatch (p : Slot .nil)
      right_inv := fun p => Fin.elim0 p }
  | .inr _, .cons => consSlot

/-- Equality of arities alone would allow a reversal of head and tail.
The signature equivalence also checks the destination of every field. -/
def comparison : SignatureEquiv (mutualBlock src) (ordinary src) where
  shape := fun _ => shapes src
  position := positions src
  next_preserved := by
    intro b i s p
    cases b
    cases i with
    | inl k =>
      let v := ((src k).get s).get p
      change v = if v.isRight then .inr (Sum.elim id id v) else .inl (Sum.elim id id v)
      cases v <;> rfl
    | inr k =>
      cases (s : Tag) with
      | nil => exact nomatch (p : Slot .nil)
      | cons => cases (p : Slot .cons) <;> rfl

noncomputable section

/-- Public trees of the read block are the original list polynomial
composed at each designated field. -/
def publicEquivalence (k : K) :
    (composed src).Fix () k ≃ (ordinary src).Fix () (.inl k) :=
  (publicEquiv (base src) (selected src) () k).trans
    ((comparison src).fixEquiv () (.inl k))

def listEquivalence (k : K) :
    List ((ordinary src).Fix () (.inl k)) ≃ (ordinary src).Fix () (.inr k) :=
  ((Equiv.listEquivOfEquiv ((comparison src).fixEquiv () (.inl k)).symm).trans
    (pack (base src) (selected src) () k)).trans ((comparison src).fixEquiv () (.inr k))

/-- The same constructor methods give the same fold in the ordinary
declaration and in its indexed mutual presentation. -/
theorem fold {Y : Unit → (K ⊕ K) → Type} (A : Algebra (ordinary src) Y)
    (i : K ⊕ K) (x : (mutualBlock src).Fix () i) :
    Fix.fold (ordinary src) A.act () i ((comparison src).fixEquiv () i x) =
      Fix.fold (mutualBlock src) ((comparison src).pullAlgebra A).act () i x :=
  (comparison src).fold_toFix A () i x

variable {Y : Unit → (K ⊕ K) → Type}

/-- Ordinary constructor methods, transported through the recovered
signature to the public and list components. -/
def methods (B : Algebra (ordinary src) Y) :
    _root_.CategoryTheory.Endofunctor.Algebra (mutualBlock src).endofunctor where
  a := Y
  str := fun b i => ↾(((comparison src).pullAlgebra B).act b i)

/-- An arbitrary simultaneous fold, including its nil and cons methods,
has the same result on a public constructor as the composite polynomial. -/
theorem public_fold (B : Algebra (ordinary src) Y)
    (k : K) (t : (composed src).Fix () k) :
    Fix.fold (ordinary src) B.act () (.inl k) (publicEquivalence src k t) =
      Fix.fold (composed src) (FreeAdjunction.pointwiseAlgebra _
        ((ListExpansion.restrictAlgebra (base src) (selected src)).obj (methods src B))).act () k t :=
  (fold src B (.inl k) (publicEquiv (base src) (selected src) () k t)).trans
    (ListExpansion.restrict_fold (base src) (selected src) (methods src B) () k t)

end
end Lists
end Mettapedia.Languages.Lean.Spec.Nested.Polynomial
