module

public import Mettapedia.GSLT.Compilation.Correctness.TypedReadback
public import Mettapedia.GSLT.Control.OperatorComposition

/-!
# Composition on proof images

Terms under binders, assignments and scoped answers all move along
the same operator interpretation. Rule occurrences follow their own
index maps. If two successive reads succeed, direct readback along
the composed map recovers precisely the second witness. This also
pins the witness when the target admits many different proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open MatchOrder (Names keys pattern)
open Control.OperatorTemplates (Action term compose applied unit)

variable {f g : Action} {i j : Nat → Nat}

theorem Assignment.comp {a b c : Bindings}
    (p : Assignment f a b) (q : Assignment g b c) :
    Assignment (compose f g) a c := by
  refine ⟨p.unique,q.pairs.trans ?_⟩
  have all := p.pairs.map (fun v => (v.1,term g v.2))
  simpa only [List.map_map,Function.comp_def,applied] using all

mutual
theorem Carries.comp {d e h : Witness}
    (p : Carries f i d e) (q : Carries g j e h) :
    Carries (compose f g) (j ∘ i) d h := by
  cases p with
  | base h =>
    cases q with
    | base l => exact .base (h.comp l)
  | step y first in1 out1 =>
    cases q with
    | step _ last in2 out2 =>
      rw [← applied]
      exact .step y (Carries.comp first last) (in1.comp in2) (out1.comp out2)
  | rule k h ps =>
    cases q with
    | rule _ l qs => exact .rule k (h.comp l) (Carries.list ps qs)
  | all ps =>
    cases q with
    | all qs => exact .all (Carries.list ps qs)
termination_by sizeOf d

theorem Carries.list {ds es hs : List Witness}
    (p : List.Forall₂ (Carries f i) ds es) (q : List.Forall₂ (Carries g j) es hs) :
    List.Forall₂ (Carries (compose f g) (j ∘ i)) ds hs := by
  cases p with
  | nil => cases q;exact .nil
  | cons fst tail =>
    cases q with
    | cons left rest => exact .cons (Carries.comp fst left) (Carries.list tail rest)
termination_by sizeOf ds
end

namespace Readback

variable {A B C : AuthoredStages.Stage} {l m n : Syntax.LanguageDef.Source}
  {a b c : Engine.RelationEnv} {x y z : Pattern} {d e h : Witness}

theorem via (one : transfer f i m b l a x d = some (e,y))
    (two : transfer g j n c m b (term f x) e = some (h,z)) :
    transfer (compose f g) (j ∘ i) n c l a x d = some (h,z) := by
  obtain ⟨u,first,moved,mid,rfl⟩ := (transfer_iff ..).mp one
  obtain ⟨v,next,sent,valid,rfl⟩ := (transfer_iff ..).mp two
  obtain rfl := Option.some.inj
    (((checkStep_eq_some_iff ..).mpr mid).symm.trans ((checkStep_eq_some_iff ..).mpr next))
  apply (transfer_iff ..).mpr
  exact ⟨_,first,moved.comp sent,by rw [applied,applied];exact valid,applied _ _ _⟩

variable {p : A.Visit} {q : B.Visit} {r : C.Visit}
    {v w : ContextualReduction.Judgment}

theorem sends.comp (one : sends f i p v q) (two : sends g j q w r) :
    sends (compose f g) (j ∘ i) p w r := by
  obtain ⟨source,_,left,_,first,last⟩ := one
  obtain ⟨_,target,right,question,before,after⟩ := two
  exact ⟨source,target,left.comp right,question,by rw [before,first,applied],
    by rw [after,last,applied]⟩

theorem direct_observation {k m : Nat}
    (one : q ∈ images B f i p v k) (two : r ∈ images C g j q w m) :
    ∃ h, ∀ n ≥ h, r ∈ images C (compose f g) (j ∘ i) p w n :=
  annotated _ _ _ _ _ ((image _ _ _ _ _ one).comp (image _ _ _ _ _ two))

#print axioms via
#print axioms direct_observation

end Readback
end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
