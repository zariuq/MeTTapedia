module

public import Mettapedia.OSLF.MeTTaIL.LinearReading
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations

/-!
# When the first pass computes the declared equality

For an unconditional law that reads both ways by capture, linearity of
each input eliminates every comparison of repeated values. This covers
open subjects with arbitrary binder labels. An equation can use binders
as long as both orientations keep every required dependency in scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match ScopedEquationExecution

/-- Each side can serve as the pattern of an ordinary one-way rewrite. -/
def LinearEquations (l : LanguageDef) : Prop :=
  ∀ e ∈ l.equations, e.premises = [] ∧ ∀ d : Orientation,
    readsOriented e d = true ∧ (orientedRule e d).left.freeFvarNames.Nodup

namespace EquationClosure

theorem ordinary_linear {e : Equation} {d : Orientation}
    (read : readsOriented e d = true) (linear : (orientedRule e d).left.freeFvarNames.Nodup)
    (s : Pattern) :
    ordinary .schematic (orientedRule e d).left s = ordinary .literal (orientedRule e d).left s := by
  let r := {orientedRule e d with bindings := none}
  have plain : leftByCapture r := (readsOriented_parts read).2.1
  have same := MatchedOccurrences.identical (r := r) (s := s) (.inr plain) (.inr linear) .schematic
  rwa [matchRule_eq_matchPattern plain] at same

theorem instance_linear {env : Engine.RelationEnv} {l : LanguageDef} {T U : Theory}
    {e : Equation} (empty : e.premises = []) (d : Orientation)
    (read : readsOriented e d = true) (linear : (orientedRule e d).left.freeFvarNames.Nodup)
    {k : Nat} {s t : Pattern} (ok : Instance .schematic env l T e d k s t) :
    Instance .literal env l U e d k s t := by
  have raw := readsRaw_of_readsOriented read
  unfold Instance at ok ⊢
  simp only [orientedRule_premises, empty, raw, ite_true] at ok ⊢
  obtain ⟨_, bs, hit, _, _, valid, out⟩ := ok
  cases valid
  rw [ordinary_linear read linear] at hit
  exact ⟨read,bs,hit,[],_,.equationalNil _, (plain_output .schematic read bs).symm.trans out⟩

end EquationClosure

/-- Agreement for the least congruence, including all contextual and
structural instances, on subjects with no formation restriction. -/
theorem LinearEquations.iff_onePass {l : LanguageDef} (linear : LinearEquations l)
    {env : Engine.RelationEnv} {s t : Pattern} :
    Equivalent env l s t ↔ OnePass.Equivalent env l s t := by
  have empty : UnconditionalEquations l := fun e m => (linear e m).1
  refine ⟨?_,literal_inclusion env l empty⟩
  unfold Equivalent
  rw [equivalentSetoid_unconditional env l empty]
  change _ → (OnePass.equivalentSetoid env l).r s t
  rw [← first_layer]
  intro related
  refine Relation.EqvGen.mono ?_ _ _ related
  rintro _ _ ⟨c,h | ⟨e,mem,d,k,ok⟩⟩
  · exact .apply c (.inl h)
  · obtain ⟨read,once⟩ := (linear e mem).2 d
    exact .apply c (.inr ⟨e,mem,d,k,EquationClosure.instance_linear (empty e mem) d read once ok⟩)

#print axioms LinearEquations.iff_onePass

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
