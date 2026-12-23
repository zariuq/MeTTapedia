module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EmbeddingServices

/-!
# Weakening with proof permissions

A position opens its child under the binders declared there. A
projection reads the two selected ports in the old context. The
conversions before and after the call keep their own endpoints in
either case.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Reopening

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open Motion (Endpoint AtPoint Query observe Goal Point Sequent)
open FormationSensitive (ContextFormation)
open FamilyReading.Receiving
open PathPremises (Shape)

open PathPremises (follows step)
open PathConversion (directed)

variable {P : Program} {n m : Nat} (f : Reopening P)
    {x y : Point P.root.judgments}

private def cites (xs : List P.Claim) := xs.map fun q => (q.val,false)

private theorem chain {qs : List P.Claim}
    (steps : follows (directed observe) x y (cites qs)) :
    follows (directed observe) (f.point x) (f.point y) (cites (qs.map f.claim)) := by
  induction qs generalizing x with
  | nil =>
    have eq : x = y := of_decide_eq_true steps
    cases eq
    exact decide_eq_true rfl
  | cons q qs ih =>
    cases seen : observe q.val with
    | equation u v =>
      have same : observe (f.claim q).val = .equation (f.point u) (f.point v) := by
        rw [claim,shape,seen]; rfl
      simp only [cites,List.map_cons,follows,step,directed,seen,Bool.false_eq_true,↓reduceIte,
        Bool.and_eq_true,decide_eq_true_eq] at steps
      obtain ⟨rfl,tail⟩ := steps
      simpa only [cites,List.map_cons,follows,step,directed,same,Bool.false_eq_true,↓reduceIte,
        decide_eq_true_eq,decide_true,Bool.true_and] using ih tail
    | _ => simp [cites,follows,step,directed,seen] at steps

private theorem placed {key : Program.Key} {q center inner : P.Claim} {before after : List P.Claim}
    (all : projections P) (granted : P.permits q (key,center,before,inner,after))
    (available : ∀ p ∈ before ++ inner :: after, P.closed p ∧ Stable p) :
    P.closed (f.claim q) := by
  obtain ⟨part,ends⟩ := Bool.and_eq_true_iff.mp granted
  have inside : ∃ g : Reopening P,
      P.child key (f.claim center).val = some (g.claim inner).val := by
    cases key with
    | inl => exact f.position (of_decide_eq_true part)
    | inr => exact ⟨f,f.service all (of_decide_eq_true part)⟩
  obtain ⟨g,child⟩ := inside
  refine Program.closed_by_use (use := .inl (key,f.claim center,before.map f.claim,
    g.claim inner,after.map f.claim)) ?_ ?_
  · refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true child,?_⟩
    simp only [List.isEmpty_map]
    dsimp only at ends
    split at ends
    · rename_i empty
      obtain rfl := of_decide_eq_true ends
      simp [empty]
    · rename_i nonempty
      rw [ite_eq_right nonempty]
      unfold PathConversion.aligned at ends ⊢
      split at ends
      · rename_i s t a b first second
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
        have outer : step observe (f.claim q).val = some (f.point s,f.point t) :=
          Motion.observed_step.mpr (by rw [claim,shape,Motion.observed_step.mp first]; rfl)
        have middle : step observe (f.claim center).val = some (f.point a,f.point b) :=
          Motion.observed_step.mpr (by rw [claim,shape,Motion.observed_step.mp second]; rfl)
        rw [outer,middle]
        exact Bool.and_eq_true_iff.mpr ⟨f.chain left,f.chain right⟩
      · contradiction
  · intro p mem
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨s,h,rfl⟩ := List.mem_map.mp left
      exact (available s (List.mem_append_left _ h)).2 f
    rcases List.mem_cons.mp right with rfl | tail
    · exact (available inner (List.mem_append_right _ List.mem_cons_self)).2 g
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp tail
    exact (available s (List.mem_append_right _ (List.mem_cons_of_mem _ h))).2 f

theorem permission (h : Region P) (all : projections P) (q : P.Claim) (use : P.Use)
    (yes : P.grants q use) (ready : ∀ p ∈ P.premises use, P.closed p ∧ Stable p) :
    P.closed (f.claim q) := by
  rcases use with ⟨key,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
  · exact f.placed all yes ready
  · obtain ⟨_,x,y,path,equal⟩ := (P.conversion_iff .modulo q law).mp yes
    have applied := (P.conversion_iff .modulo (f.claim q) (f.claim law)).mpr
      ⟨rfl,f.point x,f.point y,by rw [claim,shape,path]; rfl,by rw [claim,shape,equal]; rfl⟩
    refine Program.closed_by_use applied fun p mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact (ready law List.mem_cons_self).2 f
  · obtain ⟨s,here,used⟩ := (P.provider_iff .modulo q i j ps).mp yes
    obtain ⟨ts,l,r,typ⟩ := projection all (List.mem_of_getElem? here)
    simp [Service.supports,Service.picks,typ] at used
  · have shown : Program.Shows r q := ⟨fuel,Program.display_iff.mp yes⟩
    exact Program.closed_of_shows (f.display h.plain q r shown) ((ready r List.mem_cons_self).2 f)
  · obtain ⟨_,_,inside⟩ := (P.congruence_iff ..).mp yes
    obtain ⟨g,target⟩ := f.field (Column.inside h.scalar q.property inside)
    obtain ⟨j,width,next⟩ := Column.permission h.distinct target
    have applied := (P.congruence_iff .modulo (f.claim q) (g.claim r) j).mpr ⟨rfl,width,next⟩
    refine Program.closed_by_use applied fun p mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact (ready r List.mem_cons_self).2 g

structure Admissible (P : Program) : Prop extends Region P where
  roots : exposed P
  services : projections P

theorem stable (h : Admissible P) {q : P.Claim} (proof : P.closed q) : Stable q := by
  refine Program.closed_induction (M := Stable) ?_ ?_ proof
  · intro x go g
    exact Program.closed_by_rule (g.advance h.formed h.roots go)
  · intro x u grant ready g
    exact g.permission h.toRegion h.services x u grant ready

#print axioms stable

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Reopening
