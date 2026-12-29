module

public import Mettapedia.OSLF.Syntax.SealedCodePresentation
public import Mettapedia.OSLF.Syntax.RelatedFields
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Counting leaves and choosing one

In the literal-name calculus, a free name or bound variable is one
leaf. Abstraction and staging do not add an application. Interpret
a term once as its type of leaf routes, once as a pair of numbers.
Their comparison numbers each route and recovers it without looking
at the name at the end of the route.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.SealedCodePresentation.Leaves

open TypeModel FieldScopes

def routes : TypeModel.{1} sig where
  value _ := Type
  operation
    | Op.sym _, _ => Unit
    | Op.lam, xs => xs.1 (fun _ _ => Unit)
    | Op.app, xs => Sum (xs.1 Valuation.nil) (xs.2.1 Valuation.nil)
    | Op.quote, xs => xs.1 Valuation.nil
    | Op.lift, xs => xs.1 Valuation.nil
    | Op.drop, xs => xs.1 Valuation.nil

def counts : TypeModel sig where
  value _ := Nat × Nat
  operation
    | Op.sym _, _ => (1, 0)
    | Op.lam, xs => xs.1 (fun _ _ => (1, 0))
    | Op.app, xs =>
      let l := xs.1 Valuation.nil
      let r := xs.2.1 Valuation.nil
      (l.1 + r.1, l.2 + r.2 + 1)
    | Op.quote, xs => xs.1 Valuation.nil
    | Op.lift, xs => xs.1 Valuation.nil
    | Op.drop, xs => xs.1 Valuation.nil

structure Numbered (A : Type) (n : Nat × Nat) where
  index : A ≃ Fin n.1
  balance : n.1 = n.2 + 1

def leaf : Numbered Unit (1, 0) := ⟨finOneEquiv.symm, by decide⟩

def fork {A B : Type} {l r : Nat × Nat} (x : Numbered A l) (y : Numbered B r) :
    Numbered (Sum A B) (l.1 + r.1, l.2 + r.2 + 1) where
  index := (Equiv.sumCongr x.index y.index).trans finSumFinEquiv
  balance := by
    change l.1 + r.1 = l.2 + r.2 + 1 + 1
    rw [x.balance, y.balance]
    omega

abbrev Match : Related.Relation routes counts := fun _ A n => Numbered A n

def compatible : Related.Compatible Match := by
  intro s op l r fields
  cases op with
  | sym => exact leaf
  | app =>
    exact fork (fields _ .zero Valuation.nil Valuation.nil (fun _ x => nomatch x))
      (fields _ (.succ .zero) Valuation.nil Valuation.nil (fun _ x => nomatch x))
  | lam => exact fields _ .zero (fun _ _ => Unit) (fun _ _ => (1, 0)) (fun _ _ => leaf)
  | quote | lift | drop =>
    exact fields _ .zero Valuation.nil Valuation.nil (fun _ x => nomatch x)

variable {n : Nat}

abbrev Route (t : Code n) : Type := routes.eval t.val (fun _ _ => Unit)

def measure (t : Code n) : Nat × Nat :=
  counts.eval t.val (fun _ _ => (1, 0))

/-- The bijection and the arithmetic law for every open term. -/
def number (t : Code n) : Numbered (Route t) (measure t) :=
  Related.compare Match compatible t (fun _ _ => Unit) (fun _ _ => (1, 0)) (fun _ _ => leaf)

theorem one_more (t : Code n) : (measure t).1 = (measure t).2 + 1 :=
  (number t).balance

def routeIndex (t : Code n) : Route t ≃ Fin ((measure t).2 + 1) :=
  (number t).index.trans (finCongr (one_more t))

/-- Exactly the application-free terms have no choice of occurrence. -/
theorem unique_route_iff (t : Code n) :
    Subsingleton (Route t) ↔ (measure t).2 = 0 := by
  constructor
  · intro h
    let bottom : Fin ((measure t).2 + 1) := 0
    let top := Fin.last (measure t).2
    have same := (routeIndex t).symm.injective
      (h.elim ((routeIndex t).symm top) ((routeIndex t).symm bottom))
    exact congrArg Fin.val same
  · intro h
    constructor
    intro x y
    apply (routeIndex t).injective
    apply Fin.ext
    have hx := ((routeIndex t) x).isLt
    have hy := ((routeIndex t) y).isLt
    omega

def twice : Code 0 := present (.lam (.app (.var 0) (.var 0)))

/-- A reader identifying the two uses of the same binder cannot have
a left inverse. The argument does not assume a particular name encoding. -/
theorem no_recovery {B : Type} (read : Route twice → B)
    (same : read (Sum.inl ()) = read (Sum.inr ())) :
    ¬ ∃ decode : B → Route twice, Function.LeftInverse decode read := by
  rintro ⟨_, inverse⟩
  have wrong : (Sum.inl () : Unit ⊕ Unit) = Sum.inr () := inverse.injective same
  cases wrong

end Mettapedia.OSLF.Binding.SealedCodePresentation.Leaves
