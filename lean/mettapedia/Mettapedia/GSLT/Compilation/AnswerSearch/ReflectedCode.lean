module

public import Mettapedia.GSLT.Compilation.AnswerSearch.LocalLaws
public import Mettapedia.Languages.MeTTa.PeTTa.Unifying

/-!
# Unfolding in a language with reflective space reads

A reduction that preserves an equation's computation need not preserve
the visible row containing its body. The wildcard query already observes
the entire public bag. Conversely preserving that bag preserves all
pure pattern/template query bags. First-answer and effectful observers
can require the stronger, ordered condition.

Leaving both versions callable under the same name is also observable.
The unifying machine selects from the private equations followed by
the live public ones. Its candidate and activation laws below make
the extra alternatives and the shift of the fresh supply explicit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.ReflectedCode

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program Equation query loadedAtoms matchValue)
open CompletedEquations

def SameQueries (xs ys : List Atom) : Prop :=
  ∀ pat body, (query xs pat body : Multiset Atom) = ↑(query ys pat body)

theorem wildcard (xs : List Atom) (x : String) : query xs (.var x) (.var x) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [← List.singleton_append,SpaceSemantics.query_append,ih]
    simp [query,matchValue,matchAtom,Subst.lookup,applySubst]

theorem same_iff (xs ys : List Atom) : SameQueries xs ys ↔ xs.Perm ys := by
  constructor
  · intro h
    have e := h (.var "row") (.var "row")
    rw [wildcard,wildcard] at e
    exact Multiset.coe_eq_coe.mp e
  · intro equivalent pat body
    exact Multiset.coe_eq_coe.mpr (equivalent.filterMap _)

theorem ordered_iff (xs ys : List Atom) :
    (∀ pat body, query xs pat body = query ys pat body) ↔ xs = ys := by
  constructor
  · intro h
    simpa only [wildcard] using h (.var "row") (.var "row")
  · rintro rfl _ _
    rfl

theorem loaded_iff {xs ys : List Atom} {p q : Program}
    (first : SpaceSemantics.collect xs = .ok p) (second : SpaceSemantics.collect ys = .ok q) :
    SameQueries (Effects.loaded p).core (Effects.loaded q).core ↔ xs.Perm ys := by
  change SameQueries (loadedAtoms p) (loadedAtoms q) ↔ _
  rw [SpaceSemantics.loadedAtoms_collect first,SpaceSemantics.loadedAtoms_collect second,same_iff]

/-- The other atoms can include copies of either version. -/
theorem one_body (pre post : List Atom) (f : String) (args : List Atom) (a b : Atom) :
    SameQueries (pre ++ (Equation.mk f args a).toAtom :: post)
      (pre ++ (Equation.mk f args b).toAtom :: post) ↔ a = b := by
  rw [same_iff,List.perm_append_left_iff,← List.singleton_append,← List.singleton_append
    (x := (Equation.mk f args b).toAtom),List.perm_append_right_iff]
  simp [Equation.toAtom]

/-- A valid local optimization, in a fixed evaluation context, can
change the result of reading the very same equation as data. -/
theorem let_is_visible (p : Program) (w z : World) (ans : Answers)
    (env : Subst) (x : String) (fresh : env.lookup x = none)
    (pre post : List Atom) (f : String) (args : List Atom) (e : Atom) :
    let original := Atom.expression [.symbol "let",.var x,e,.var x]
    (Completes p (.evaluate env original) w ans z ↔ Completes p (.evaluate env e) w ans z) ∧
    ¬ SameQueries (pre ++ (Equation.mk f args original).toAtom :: post)
      (pre ++ (Equation.mk f args e).toAtom :: post) := by
  refine ⟨LocalLaws.let_return fresh e,?_⟩
  rw [one_body]
  intro eq
  have smaller : sizeOf e <
      sizeOf (Atom.expression [.symbol "let",.var x,e,.var x]) := by
    simp
    omega
  rw [eq] at smaller
  exact lt_irrefl _ smaller

namespace Private

open Unifying (candidates selections codeEquations)

/-- Exact separation criterion at one head and arity. No condition
on unrelated names, other arities or the size of the store occurs. -/
theorem isolated_iff (state : Effects.State) (code : List Equation) (f : String) (n : Nat) :
    candidates (codeEquations state code) f n = candidates code f n ↔
      candidates (LiveEquations.liveEquations state) f n = [] := by
  simp [codeEquations,candidates]

theorem activate_append (env : Subst) (vs : List Atom) (i : Nat) (xs ys : List Equation) :
    selections env vs i (xs ++ ys) =
      (do
        let l ← selections env vs i xs
        let r ← selections env vs (i + xs.length) ys
        pure (l ++ r)) := by
  induction xs generalizing i with
  | nil => simp [selections]
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,selections,ih]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]
    cases selections env vs (i+1) xs <;>
      cases selections env vs (i + (xs.length + 1)) ys <;>
      cases Unifying.unifyArguments env (x.arguments.map (Unifying.rename i)) vs <;> rfl

theorem simultaneous (state : Effects.State) (code : List Equation) (f : String)
    (env : Subst) (vs : List Atom) (i : Nat) {xs ys : List Unifying.Control}
    (privateRows : selections env vs i (candidates code f vs.length) = some xs)
    (publicRows : selections env vs (i + (candidates code f vs.length).length)
      (candidates (LiveEquations.liveEquations state) f vs.length) = some ys) :
    selections env vs i (candidates (codeEquations state code) f vs.length) =
      some (xs ++ ys) := by
  have append : candidates (codeEquations state code) f vs.length =
      candidates code f vs.length ++ candidates (LiveEquations.liveEquations state) f vs.length :=
    List.filter_append _ _
  rw [append,activate_append,privateRows,publicRows]
  rfl

end Private
end Mettapedia.GSLT.Compilation.AnswerSearch.ReflectedCode
