module

public import Mettapedia.OSLF.Framework.ObserverBagSteps

/-!
# Repeated cuts recover multiplicity up to the observer's equality

The observer sees a value of each selected member and may continue on
the actual residual. Two bags are bisimilar for these experiments exactly
when their projected lists are permutations. No decidable equality on
observable values and no bound on bag size are needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

namespace Bag

universe u

variable {A : Type u} {observe : Pattern → A}
  {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {sort : String}
  {R : List Pattern → List Pattern → Prop}

structure Bisimulation (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (sort : String)
    (observe : Pattern → A) (R : List Pattern → List Pattern → Prop) : Prop where
  symmetric : ∀ {xs ys}, R xs ys → R ys xs
  next : ∀ {xs ys item rest}, R xs ys → Peels base lang sort xs item rest →
    ∃ choice tail, Peels base lang sort ys choice tail ∧
      observe item = observe choice ∧ R rest tail

def Bisimilar (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (sort : String)
    (observe : Pattern → A) (xs ys : List Pattern) : Prop :=
  ∃ R, Bisimulation base lang sort observe R ∧ R xs ys

theorem reconstruct (clear : Isolated lang (select sort) (rule sort))
    (h : Bisimulation base lang sort observe R) :
    ∀ xs ys, R xs ys → (xs.map observe).Perm (ys.map observe) := by
  intro xs
  induction xs with
  | nil =>
    intro ys related
    cases ys with
    | nil => exact .nil
    | cons item rest =>
      have chosen : Peels base lang sort (item :: rest) item rest :=
        (peel_iff clear).mpr ⟨0, by simp, rfl, rfl⟩
      obtain ⟨a,bs,impossible,_,_⟩ := h.next (h.symmetric related) chosen
      obtain ⟨i,hi,_⟩ := (peel_iff clear).mp impossible
      cases hi
  | cons item rest ih =>
    intro ys related
    have chosen : Peels base lang sort (item :: rest) item rest :=
      (peel_iff clear).mpr ⟨0, by simp, rfl, rfl⟩
    obtain ⟨a,bs,next,e,r⟩ := h.next related chosen
    have perm := (peel_perm clear next).map observe
    rw [List.map_cons,e]
    exact ((ih bs r).cons _).trans perm

theorem mapped_bisimulation (base : BasePremiseEvaluator)
    (clear : Isolated lang (select sort) (rule sort)) (observe : Pattern → A) :
    Bisimulation base lang sort observe
      (fun xs ys => (xs.map observe).Perm (ys.map observe)) where
  symmetric p := p.symm
  next := by
    intro xs ys item rest p step
    have q := ((peel_perm clear step).map observe).trans p
    have mem : observe item ∈ ys.map observe := q.subset (List.mem_cons_self ..)
    obtain ⟨a,ha,e⟩ := List.mem_map.mp mem
    obtain ⟨bs,chosen⟩ := peel_member base clear ha
    refine ⟨a,bs,chosen,e.symm,?_⟩
    have eq := q.trans ((peel_perm clear chosen).map observe).symm
    rw [List.map_cons,List.map_cons,e] at eq
    exact eq.cons_inv

theorem bisimilar_iff (base : BasePremiseEvaluator)
    (clear : Isolated lang (select sort) (rule sort)) (observe : Pattern → A)
    (xs ys : List Pattern) :
    Bisimilar base lang sort observe xs ys ↔
      (xs.map observe).Perm (ys.map observe) :=
  ⟨fun ⟨_,h,r⟩ => reconstruct clear h _ _ r,
    fun perm => ⟨_,mapped_bisimulation base clear observe,perm⟩⟩

theorem duplicate_visible (base : BasePremiseEvaluator)
    (clear : Isolated lang (select sort) (rule sort))
    (observe : Pattern → A) (a : Pattern) :
    ¬ Bisimilar base lang sort observe [a] [a,a] := by
  intro h
  have length := ((bisimilar_iff base clear observe _ _).mp h).length_eq
  have impossible : 1 = 2 := length
  cases impossible

end Bag

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

