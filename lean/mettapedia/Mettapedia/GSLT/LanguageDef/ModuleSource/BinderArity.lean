module

public import Mettapedia.OSLF.MeTTaIL.DerivedContexts

/-! # The display names of simultaneous source binders

An all-index spelling supplies no display names. A named simultaneous
binder supplies one name per bound variable, even in a variadic slot.
The check runs on written terms, before a beta or eta transformation can
remove the source binder. Quantified premises contribute their body terms.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedContexts

structure Fault where
  row : String
  expected : Nat
  supplied : Nat
  deriving DecidableEq, Repr

mutual
  /-- Each pair records the declared arity and the length of a nonempty
  name list. Anonymous binders place no restriction on the arity. -/
  def groups : Pattern → List (Nat × Nat)
    | .bvar _ | .fvar _ => []
    | .apply _ args | .collection _ args _ => groupsList args
    | .lambda _ body => groups body
    | .multiLambda n ns body =>
      if ns.isEmpty then groups body else (n,ns.length) :: groups body
    | .subst body value => groups body ++ groups value

  def groupsList : List Pattern → List (Nat × Nat)
    | [] => []
    | p :: ps => groups p ++ groupsList ps
end

theorem groupsList_eq_flatMap (xs : List Pattern) : groupsList xs = xs.flatMap groups := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [groupsList,ih]

/-- Every named group at a subterm occurs in the entire source, including
through either argument of a substitution and elements of collections. -/
theorem mem_fill {p : Pattern} {g : Nat × Nat} (h : g ∈ groups p) (site : OneHoleContext) :
    g ∈ groups (site.fill p) := by
  induction site with
  | hole => exact h
  | apply _ _ _ _ ih | collection _ _ _ _ _ ih =>
    simp [OneHoleContext.fill,groups,groupsList_eq_flatMap,ih]
  | lambda _ _ ih => exact ih
  | multiLambda n ns c ih => simp [OneHoleContext.fill,groups]; split <;> simp [ih]
  | substBody _ _ ih => exact List.mem_append_left _ ih
  | substReplacement _ _ ih => exact List.mem_append_right _ ih

def rows (l : LanguageDef.Source) : List (String × List Pattern) :=
  (l.rewrites.map fun r => (r.name,r.left :: r.right :: r.premises.flatMap LanguageDef.Source.premisePatterns)) ++
  (l.equations.map fun e => (e.name,e.left :: e.right :: e.premises.flatMap LanguageDef.Source.premisePatterns))

/-- The first inconsistent named group and the row that supplied it. -/
def first? (l : LanguageDef.Source) : Option Fault :=
  (rows l).findSome? fun (label,ps) =>
    (ps.findSome? fun p => (groups p).find? fun g => g.1 != g.2).map (fun g => ⟨label,g.1,g.2⟩)

/-- Exactness covers every row, root and named simultaneous binder. -/
theorem first_none_iff (l : LanguageDef.Source) :
    first? l = none ↔ ∀ row ∈ rows l, ∀ p ∈ row.2, ∀ g ∈ groups p, g.1 = g.2 := by
  simp [first?,List.findSome?_eq_none_iff,List.find?_eq_none]

theorem named_arity {l : LanguageDef.Source} (ok : first? l = none) {row : String × List Pattern}
    (appears : row ∈ rows l) (context : OneHoleContext) {n : Nat} {ns : List String} {body : Pattern}
    (contains : context.fill (.multiLambda n ns body) ∈ row.2) (named : ns ≠ []) : ns.length = n := by
  have found : (n,ns.length) ∈ groups (.multiLambda n ns body) := by simp [groups,named]
  exact ((first_none_iff l).mp ok row appears _ contains _ (mem_fill found context)).symm

end Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity
