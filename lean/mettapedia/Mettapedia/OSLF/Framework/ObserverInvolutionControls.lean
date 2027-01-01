module

public import Mettapedia.OSLF.Framework.ObserverInvolutionDeclaration
public import Mettapedia.OSLF.Framework.ObserverInvolutionRules

/-!
# Sharp boundaries for a single involution

Arbitrarily long raw representatives coexist with two different root
classes. A head query can see F even at a plain atom. Inertness alone
does not justify normalizing the source before applying a rule: another
head may inspect F below itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Unary

open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts

variable {f c : String} {p q t : Pattern} {xs ys : List Pattern}

def tower (f : String) (p : Pattern) : ℕ → Pattern
  | 0 => p
  | n+1 => wrap f (wrap f (tower f p n))

theorem tower_same (f : String) (p : Pattern) (n : ℕ) :
    (theory f).r (tower f p n) p := by
  induction n with
  | zero => exact (theory f).refl _
  | succ n ih => exact (theory f).trans (cancel _ _) ih

theorem tower_strict (f : String) (p : Pattern) :
    StrictMono (fun n => sizeOf (tower f p n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp [tower,wrap]
  omega

theorem tower_distinct (f : String) (p : Pattern) : Function.Injective (tower f p) :=
  fun _ _ h => (tower_strict f p).injective (congrArg sizeOf h)

/-- All presentations of a class cannot generally be listed, even for
this single linear equation. -/
theorem unbounded (f : String) (p : Pattern) (limit : ℕ) :
    ∃ t, (theory f).r p t ∧ limit < sizeOf t :=
  ⟨_,(theory f).symm (tower_same f p (limit + 1)),
    Nat.lt_of_succ_le ((tower_strict f p).id_le _)⟩

theorem normal_only_incomplete (h : argument f (normal f p) = none) :
    (∃ t, (theory f).r p (wrap f t)) ∧ ¬ ∃ t, normal f p = wrap f t := by
  refine ⟨⟨wrap f p,(theory f).symm (cancel _ _)⟩,?_⟩
  rintro ⟨t,e⟩
  rw [e,argument_wrap] at h
  cases h

/-- This counterexample has no rule at F. Its G rule looks for an F
immediately below the G. -/
inductive LooksInside (f c : String) : Pattern → Pattern → Prop where
  | take (p : Pattern) : LooksInside f c (wrap c (wrap f p)) p

theorem hidden (other : c ≠ f) (x : String) :
    Inert f (LooksInside f c) ∧
    Modulo f (LooksInside f c) (wrap c (.fvar x)) (wrap f (.fvar x)) ∧
    (∀ y, ¬ LooksInside f c (normal f (wrap c (.fvar x))) y) ∧
    ¬ Stable f (LooksInside f c) := by
  have inert : Inert f (LooksInside f c) := by
    intro t u step
    unfold wrap at step
    generalize h : Pattern.apply f [t] = pat at step
    cases step
    exact other (Pattern.apply.inj h).1.symm
  have moved : Modulo f (LooksInside f c) (wrap c (.fvar x)) (wrap f (.fvar x)) :=
    ⟨_,_,fill (.apply c [] .hole []) ((theory f).symm (cancel _ _)),.take _,(theory f).refl _⟩
  have stuck (y : Pattern) : ¬ LooksInside f c (normal f (wrap c (.fvar x))) y := by
    have e : normal f (wrap c (.fvar x)) = wrap c (.fvar x) :=
      (ordinary_iff other).mp ((theory f).refl _)
    rw [e]
    intro h
    cases h
  refine ⟨inert,moved,stuck,?_⟩
  intro stable
  obtain ⟨y,h,_⟩ := ((normal_suffices_iff inert).mpr stable _ _).mp moved
  exact stuck y h

namespace Controls

open Declaration
open Engine

def atom (c : String) : GrammarRule where
  label := c
  category := "Term"
  params := []
  syntaxPattern := [.terminal c]

def unitary (c : String) : GrammarRule where
  label := c
  category := "Term"
  params := [.simple "t" (.base "Term")]
  syntaxPattern := [.terminal c]

def language : LanguageDef.Source where
  name := "Unary"
  types := ["Term"]
  terms := [atom "a",atom "b",unitary "F",unitary "G"]
  equations := [law "F" "Term"]
  rewrites := []

theorem isolated : Isolated language "F" "Term" := ⟨rfl,rfl,rfl,rfl⟩

theorem same_under_binders (env : RelationEnv) :
    ReferenceStep.Equivalent env language
      (.lambda (some "x") (.multiLambda 2 ["x","z"]
        (wrap "G" (wrap "F" (wrap "F" (.bvar 2))))))
      (.lambda (some "x") (.multiLambda 2 ["x","z"] (wrap "G" (.bvar 2)))) :=
  isolated.reference_iff.mpr rfl

theorem wrong_level (env : RelationEnv) :
    ¬ ReferenceStep.Equivalent env language
      (.lambda (some "x") (.multiLambda 2 ["x","z"]
        (wrap "G" (wrap "F" (wrap "F" (.bvar 2))))))
      (.lambda (some "x") (.multiLambda 2 ["x","z"] (wrap "G" (.bvar 0)))) := by
  rw [isolated.reference_iff]
  decide +kernel

theorem two_classes (env : RelationEnv) :
    ReferenceStep.Equivalent env language (wrap "F" (wrap "F" p)) p ∧
    ¬ ReferenceStep.Equivalent env language (wrap "F" p) p :=
  ⟨isolated.reference_iff.mpr (normal_twice _ _),
    fun h => normal_distinct _ _ (isolated.reference_iff.mp h)⟩

theorem finite_at_atom :
    Reach "F" (.apply "a" []) (wrap "F" (.apply "a" [])) ∧
    ¬ Reach "F" (.apply "a" []) (.apply "b" []) := by
  have e : entries (normal "F" (.apply "a" [])) = [.apply "a" []] := by
    rw [entries]
    rfl
  rw [reach_iff,reach_iff,carrier,e]
  decide +kernel

end Controls

end Mettapedia.OSLF.Framework.ObserverExtension.Unary

