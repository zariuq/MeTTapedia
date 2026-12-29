module

public import Mettapedia.GSLT.Core.InevitableCompletions

/-!
# Partial successor listings

When the only information about missing edges is a local completeness
flag, both completion bounds can be computed without enumerating the
missing edges. The favorable rule uses one global fact, whether the
goal is still possible anywhere. This rules out inventing an exit when
there is no candidate for success.

An incomplete listing may already refute universal progress. A known
cycle outside every possible goal suffices. A complete empty listing
certifies a deadlock. An empty prefix alone permits both outcomes when
a possible goal remains.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.InevitableObservation

universe u

variable {X : Type u} {step : X → X → Prop} {goal : X → Prop} {s : X}

/-- Success on all maximal paths supplies a finite path to success. -/
theorem Inevitable.reaches (h : Inevitable step goal s) :
    ∃ t, Relation.ReflTransGen (before step goal) s t ∧ goal t := by
  induction h with
  | hit ok => exact ⟨_, .refl, ok⟩
  | @progress x enabled _ ih =>
    by_cases ok : goal x
    · exact ⟨_,.refl,ok⟩
    obtain ⟨y,e⟩ := enabled
    obtain ⟨z,path,success⟩ := ih y e
    exact ⟨z,.head ⟨ok,e⟩ path,success⟩

/-- A partial listing of the selected steps. Each goal test may be open. -/
structure Listing (X : Type u) where
  seen : X → X → Prop
  complete : X → Prop
  test : X → Option Bool

namespace Listing

variable (L : Listing X)

def bounds : Bounds X where
  required := L.seen
  permitted x y := L.seen x y ∨ ¬L.complete x
  certain x := L.test x = some true
  possible x := L.test x ≠ some false
  allowed := Or.inl
  consistent := by
    intro x h bad
    cases h.symm.trans bad

def guarantee : Set X →o Set X where
  toFun Z := {x | L.test x = some true ∨
    L.complete x ∧ (∃ y, L.seen x y) ∧ ∀ y, L.seen x y → y ∈ Z}
  monotone' := by
    intro U V incl x h
    exact h.imp_right fun ⟨closed,e,all⟩ => ⟨closed,e,fun y a => incl (all y a)⟩

def feasible : Set X →o Set X where
  toFun Z := {x | L.test x ≠ some false ∨
    ((∃ y, L.seen x y) ∨ (¬L.complete x ∧ ∃ y, L.test y ≠ some false)) ∧
    ∀ y, L.seen x y → y ∈ Z}
  monotone' := by
    intro U V incl x h
    exact h.imp_right fun ⟨e,all⟩ => ⟨e,fun y a => incl (all y a)⟩

theorem guarantee_eq : L.guarantee.lfp = L.bounds.lower.lfp := by
  apply le_antisymm
  · apply OrderHom.lfp.mono
    rintro Z x (ok | ⟨closed,enabled,all⟩)
    · exact .inl ok
    · exact .inr ⟨enabled,fun y e => all y (e.resolve_right (not_not.mpr closed))⟩
  · apply L.bounds.lower.lfp_le
    rintro x (ok | ⟨enabled,all⟩)
    · rw [← L.guarantee.map_lfp]
      exact .inl ok
    by_cases closed : L.complete x
    · rw [← L.guarantee.map_lfp]
      exact .inr ⟨closed,enabled,fun y e => all y (.inl e)⟩
    · exact all x (.inr closed)

theorem feasible_eq : L.feasible.lfp = L.bounds.upper.lfp := by
  apply le_antisymm
  · apply L.feasible.lfp_le
    intro x h
    rw [← L.bounds.upper.map_lfp]
    rcases h with ok | ⟨enabled,all⟩
    · exact .inl ok
    refine .inr ⟨?_,all⟩
    rcases enabled with ⟨y,e⟩ | ⟨incomplete,y,goalY⟩
    · exact ⟨y,.inl e,all y e⟩
    · refine ⟨y,.inr incomplete,?_⟩
      rw [← L.bounds.upper.map_lfp]
      exact .inl goalY
  · intro x winner
    have proof := L.bounds.favorable_iff.mpr winner
    obtain ⟨y,path,goalY⟩ := proof.reaches
    clear winner path
    induction proof with
    | hit ok =>
      rw [← L.feasible.map_lfp]
      exact .inl ok
    | progress enabled _ ih =>
      rw [← L.feasible.map_lfp]
      refine .inr ⟨?_,fun z e => ih z (L.bounds.favorable.retains e)⟩
      obtain ⟨z,e⟩ := enabled
      rcases L.bounds.favorable.respects e with seen | incomplete
      · exact .inl ⟨z,seen⟩
      · exact .inr ⟨incomplete,y,goalY⟩

theorem guarantee_iff :
    s ∈ L.guarantee.lfp ↔ ∀ C : L.bounds.Completion, Inevitable C.step C.goal s := by
  rw [L.guarantee_eq,L.bounds.lower_iff]

theorem feasible_iff :
    s ∈ L.feasible.lfp ↔ ∃ C : L.bounds.Completion, Inevitable C.step C.goal s := by
  rw [L.feasible_eq,L.bounds.upper_iff]

end Listing
end Mettapedia.GSLT.InevitableObservation
