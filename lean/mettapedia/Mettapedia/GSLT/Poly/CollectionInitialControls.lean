module

public import Mettapedia.GSLT.Poly.CollectionInitial
public import Mettapedia.TypeTheory.IndexedPolynomialListExamples

/-!
# Collection equivalence under a binder

The same scoped application with a list, a bag or a set of arguments
gives three different notions of equality. The variable and abstraction
constructors retain their original scope in all three.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Poly.CollectionInitial.Controls

open _root_.CategoryTheory
open Mettapedia.TypeTheory.IndexedPolynomial
open ListExpansion ListExpansion.Examples.Scoped
open CollectionLanguage

noncomputable section

abbrev Shape (n : Nat) :=
  (nested signature arguments).obj (Public signature arguments) () n

def application {n : Nat} (xs : List (Tm n)) : Shape n := ⟨Constructor.app,fun _ => xs⟩
def abstraction {n : Nat} (x : Tm (n+1)) : Shape n := ⟨Constructor.lam,fun _ => x⟩
def variableAt {n : Nat} (i : Fin n) : Shape n :=
  ⟨Constructor.var i,fun p => nomatch (p : Empty)⟩

theorem build_app {n : Nat} (xs : List (Tm n)) :
    (nestedAlgebra signature arguments).str () n (application xs) = app xs := by
  apply congrArg (Fix.roll (polynomial := block signature arguments)
    (base := ()) (index := .inl n) Constructor.app)
  funext p
  exact (encode_eq_pack signature arguments xs).symm

theorem build_lam {n : Nat} (x : Tm (n+1)) :
    (nestedAlgebra signature arguments).str () n (abstraction x) = lam x := rfl

theorem build_var {n : Nat} (i : Fin n) :
    (nestedAlgebra signature arguments).str () n (variableAt i) = var i := by
  apply congrArg (Fix.roll (polynomial := block signature arguments)
    (base := ()) (index := .inl n) (Constructor.var i))
  funext p
  exact nomatch (p : Empty)

variable (M : Type → Type) [q : QPF.{0,0,0} M] (e : q.P = listPolynomial)

abbrev image {n : Nat} : Tm n → (model M e signature arguments).a () n :=
  read M e signature arguments () n

theorem application_iff {n : Nat} (xs ys : List (Tm n)) :
    image M e (app xs) = image M e (app ys) ↔
      collect M e (xs.map (image M e)) = collect M e (ys.map (image M e)) := by
  rw [← build_app,← build_app,collect_map,collect_map]
  refine (root_iff M e signature arguments () n (application xs) (application ys)).trans ?_
  constructor
  · intro h
    let extract : (fields M signature arguments).obj (model M e signature arguments).a () n →
        Option (M ((model M e signature arguments).a () n))
      | ⟨.app,k⟩ => some (k ())
      | _ => none
    exact Option.some.inj (congrArg extract h)
  · intro h
    apply congrArg (Sigma.mk (Constructor.app (n := n)))
    funext p
    exact h

theorem abstraction_iff {n : Nat} (x y : Tm (n+1)) :
    image M e (lam x) = image M e (lam y) ↔ image M e x = image M e y := by
  rw [← build_lam,← build_lam]
  refine (root_iff M e signature arguments () n (abstraction x) (abstraction y)).trans ?_
  constructor
  · intro h
    let extract : (fields M signature arguments).obj (model M e signature arguments).a () n →
        Option ((model M e signature arguments).a () (n+1))
      | ⟨.lam,k⟩ => some (k ())
      | _ => none
    exact Option.some.inj (congrArg extract h)
  · intro h
    apply congrArg (Sigma.mk (Constructor.lam (n := n)))
    funext p
    exact h

theorem variable_iff {n : Nat} (i j : Fin n) :
    image M e (var i) = image M e (var j) ↔ i = j := by
  constructor
  · rw [← build_var,← build_var]
    intro h
    exact Constructor.var.inj (congrArg Sigma.fst
      ((root_iff M e signature arguments () n (variableAt i) (variableAt j)).mp h))
  · rintro rfl
    rfl

/-- Swap under two abstractions. Lists retain it, bags and sets identify it. -/
theorem bag_swap (x y : Tm 2) :
    image Multiset rfl (lam (lam (app [x,y]))) =
      image Multiset rfl (lam (lam (app [y,x]))) := by
  rw [abstraction_iff,abstraction_iff,application_iff,bag_read,bag_read]
  exact Quot.sound (List.Perm.swap _ _ _)

theorem set_swap (x y : Tm 2) :
    image Finset rfl (lam (lam (app [x,y]))) =
      image Finset rfl (lam (lam (app [y,x]))) := by
  classical
  rw [abstraction_iff,abstraction_iff,application_iff,set_read,set_read]
  ext
  simp [or_comm]

/-- A bag retains both occurrences of a repeated child. -/
theorem bag_keeps_copies (x : Tm 1) :
    image Multiset rfl (lam (app [x,x])) ≠ image Multiset rfl (lam (app [x])) := by
  intro same
  rw [abstraction_iff,application_iff,bag_read,bag_read] at same
  have count := congrArg Multiset.card same
  simp at count

theorem set_forgets_copies (x : Tm 1) :
    image Finset rfl (lam (app [x,x])) = image Finset rfl (lam (app [x])) := by
  classical
  rw [abstraction_iff,application_iff,set_read,set_read]
  simp

/-- Neither quotient can confuse the inner and outer variable. -/
theorem no_capture :
    image M e (lam (lam (var (0 : Fin 2)))) ≠ image M e (lam (lam (var (1 : Fin 2)))) := by
  intro h
  rw [abstraction_iff,abstraction_iff,variable_iff] at h
  contradiction
end

end Mettapedia.GSLT.Poly.CollectionInitial.Controls
