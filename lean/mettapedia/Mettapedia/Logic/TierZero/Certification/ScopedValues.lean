module

public import Mettapedia.Logic.TierZero.Certification.Inclusion

/-!
# Substituting corresponding values

Some hosts agree only when a binder introduces a fresh variable. Here
any corresponding values may be bound. Consequently one can evaluate an
explicit substitution by extending both environments with its results.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.ProofLanguage

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels

variable {A B : Type} {r : A → B → Prop} {a : FiniteModel A} {b : FiniteModel B}
    {f : Valuation A} {g : Valuation B}

mutual
theorem relatedValue (hosts : ∀ names, Corresponds r r a b names) (args : OperandsCorrespond r r f g) :
    ∀ (p : Pattern) {xs ys}, List.Forall₂ r xs ys →
      r (eval a f xs p) (eval b g ys p)
  | .bvar i, xs, ys, h => by
      simp only [eval]
      clear * - hosts h
      induction h generalizing i with
      | nil => simpa using (hosts []).junk
      | cons head _ ih =>
        cases i with
        | zero => simpa using head
        | succ i => simpa using ih i
  | .fvar n, _, _, h => args n _ _ h
  | .apply op ps, _, _, h => by
      simp only [eval]
      exact (hosts [op]).operation op List.mem_cons_self (relatedList hosts args ps h)
  | .lambda _ body, _, _, h => by
      simp only [eval]
      exact (hosts []).lam fun _ _ one => relatedValue hosts args body (.cons one h)
  | .multiLambda _ _ body, _, _, h => by
      simp only [eval]
      refine (hosts []).lamMulti fun _ _ pointwise => relatedValue hosts args body (List.rel_append ?_ h)
      rw [List.forall₂_iff_get]
      exact ⟨by simp,fun _ _ _ => by simpa using pointwise _⟩
  | .subst body replacement, _, _, h => by
      simp only [eval]
      exact relatedValue hosts args body (.cons (relatedValue hosts args replacement h) h)
  | .collection k elems rest, xs, ys, h => by
      have start : r (restValue a f xs k rest) (restValue b g ys k rest) := by
        cases rest with
        | some n => exact args n xs ys h
        | none => exact (hosts []).collectionUnit k
      have each := relatedList hosts args elems h
      simp only [eval]
      generalize evalList a f xs elems = left at each ⊢
      generalize evalList b g ys elems = right at each ⊢
      clear * - hosts k start each
      induction each with
      | nil => exact start
      | cons one _ ih => exact (hosts []).collectionJoin k one ih

theorem relatedList (hosts : ∀ names, Corresponds r r a b names) (args : OperandsCorrespond r r f g) :
    ∀ (ps : List Pattern) {xs ys}, List.Forall₂ r xs ys →
      List.Forall₂ r (evalList a f xs ps) (evalList b g ys ps)
  | [], _, _, _ => .nil
  | p :: ps, _, _, h => .cons (relatedValue hosts args p h) (relatedList hosts args ps h)
end

theorem Positive.scopedRun {covers : A → A → Prop} {d : LanguageDef.Source}
    (positive : Positive covers a) (law : Includes covers a d)
    (shape : d.rewrites.all runs = true) (commutes : LeftCommutes a)
    {source target : Pattern} (steps : Relation.ReflTransGen (Rewrites d) source target)
    (hosts : ∀ names, Corresponds r r a b names)
    {xs ys} (around : List.Forall₂ r xs ys) :
    ∃ value, covers (eval a (stateValuation a) xs source) value ∧
      r value (eval b (stateValuation b) ys target) :=
  ⟨_,positive.run law shape commutes steps xs,
    relatedValue hosts (f := stateValuation a) (fun _ _ _ _ => (hosts []).junk) target around⟩

end Mettapedia.Logic.TierZero.Certification.ProofLanguage
