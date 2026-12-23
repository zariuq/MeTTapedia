module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMaps
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementInvariantSlots
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportPacking

/-!
# Recovering the information in a dependent sort vector

A generic sort field is a scoped term over the declaration telescope.
Matching a supplied instance recovers exactly the values at the free
coordinates of that field. Under a binder, recovery checks that the
candidate is a weakening of a term in the surrounding context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion

variable {m n : Nat}

def used (ps : List (Term m)) : Finset (Fin m) := ps.foldr (fun p u => p.support ∪ u) ∅

theorem mem_used (i : Fin m) (ps : List (Term m)) :
    i ∈ used ps ↔ ∃ p ∈ ps, i ∈ p.support := by
  induction ps with
  | nil => simp [used]
  | cons p ps ih =>
    change i ∈ p.support ∪ used ps ↔ _
    rw [Finset.mem_union,ih]
    simp

theorem combine {α : Type} (x : α) (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then some x else none) <|> (if q then some x else none)) =
      (if p ∨ q then some x else none) := by
  by_cases a : p <;> by_cases b : q <;> simp [a,b]

theorem beyond (x a : Term n) (p : Prop) [Decidable p] :
    (if p then some (rename wk x) else none).bind (Slots.outside a) =
      (if p then some x else none) := by
  by_cases h : p
  · rw [ite_eq_left h,ite_eq_left h,Option.bind_some];exact (Slots.outside_iff ..).mpr rfl
  · simp [h]

theorem lookup (p : Term m) (σ : Assignment m n) (i : Fin m) :
    Slots.lookup i p (subst σ p) = (if i ∈ p.support then some (σ i) else none) := by
  induction p generalizing n with
  | var j =>
    by_cases h : i = j
    · subst j; simp [subst,Slots.lookup,Tm.support]
    · simp [Slots.lookup,Tm.support,h]
  | const | head => simp [Slots.lookup,Tm.support]
  | app _ _ left right | pair _ _ left right =>
    simp only [subst,Slots.lookup,left,right,Tm.support,Finset.mem_union]
    exact combine ..
  | fst _ ih | snd _ ih | refl _ ih => exact ih _ _
  | id _ _ _ a b c =>
    simp only [subst,Slots.lookup,a,b,c,Tm.support,Finset.mem_union,combine]
    simp only [or_assoc]
  | lam _ ih =>
    simp only [subst,Slots.lookup,ih,liftSub,Fin.cases_succ,Tm.support,mem_outerSupport]
    exact beyond ..
  | pi _ _ left right | sigma _ _ left right =>
    simp only [subst,Slots.lookup,left,right,liftSub,Fin.cases_succ,Tm.support,Finset.mem_union,
      mem_outerSupport,beyond]
    exact combine ..

theorem fields (ps : List (Term m)) (σ : Assignment m n) (i : Fin m) :
    Slots.fields i ps (ps.map (subst σ)) =
      (if i ∈ used ps then some (σ i) else none) := by
  induction ps with
  | nil => simp [Slots.fields,used]
  | cons p ps ih =>
    rw [List.map_cons,Slots.fields,lookup,ih]
    change _ = if i ∈ p.support ∪ used ps then some (σ i) else none
    simp only [Finset.mem_union]
    exact combine ..

theorem agree (ps : List (Term m)) (σ τ : Assignment m n) :
    ps.map (subst σ) = ps.map (subst τ) ↔ ∀ i ∈ used ps, σ i = τ i := by
  rw [List.map_inj_left]
  constructor
  · intro h i used
    obtain ⟨p,mem,hit⟩ := (mem_used ..).mp used
    exact (subst_eq_iff_agree_freeVariables p _ _).mp (h p mem) i ((Tm.mem_support ..).mp hit)
  · intro all p mem
    exact (subst_eq_iff_agree_freeVariables p _ _).mpr fun i h =>
      all i ((mem_used ..).mpr ⟨p,mem,(Tm.mem_support ..).mpr h⟩)

#print axioms fields
#print axioms agree

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers
