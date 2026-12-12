module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting

/-!
# A weak correspondence along a functional bisimulation of its source

A hosting theorem is proved once, from a source defined for the compiler's own input. A second source is hosted by
the same target when it is the first source read through a functional bisimulation.

* **A functional bisimulation of sources** (`SourceBisimulation outer inner`): a relation from the states of `outer`
  to the states of `inner` that is a strong bisimulation and under which a state of `inner` is related to at most
  one state of `outer`. It is the graph of a partial map from `inner` to `outer`; its domain is closed under the
  steps of `inner`. Neither injectivity nor totality is asked: `outer` may be a quotient of a part of `inner`.
* **The carried correspondence** (`alongBisimulation`): a weak correspondence from `inner` whose potential does not
  depend on the source state gives a weak correspondence from `outer` to the same target. A target state is related
  to a state of `outer` when it is related to a state of `inner` that the bisimulation relates to it
  (`alongBisimulation_related`).
* Positive example: the identity relation (`SourceBisimulation.refl`). Negative example: a relation that forgets a
  step of `inner` is no bisimulation (`not_forth_of_forgotten_step`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)

universe uO uI uT

/-- **A functional bisimulation of sources**: a strong bisimulation between the states of `outer` and the states of
`inner` under which a state of `inner` is related to at most one state of `outer`. -/
structure SourceBisimulation (outer : GSLT.{uO}) (inner : GSLT.{uI}) where
  rel : outer.Term → inner.Term → Prop
  functional : ∀ {a b : outer.Term} {x : inner.Term}, rel a x → rel b x → a = b
  forth : ∀ {a : outer.Term} {x y : inner.Term}, rel a x → inner.Step x y → ∃ b, outer.Step a b ∧ rel b y
  back : ∀ {a b : outer.Term} {x : inner.Term}, rel a x → outer.Step a b → ∃ y, inner.Step x y ∧ rel b y

/-- The identity is a functional bisimulation. -/
def SourceBisimulation.refl (source : GSLT.{uO}) : SourceBisimulation source source where
  rel a x := a = x
  functional first second := first.trans second.symm
  forth := by
    rintro a x y rfl step
    exact ⟨y, step, rfl⟩
  back := by
    rintro a b x rfl step
    exact ⟨b, step, rfl⟩

/-- **Control**: a relation under which a related state of `inner` takes a step while the state of `outer` takes
none does not go forth. -/
theorem not_forth_of_forgotten_step {outer : GSLT.{uO}} {inner : GSLT.{uI}}
    (rel : outer.Term → inner.Term → Prop) {a : outer.Term} {x y : inner.Term} (related : rel a x)
    (step : inner.Step x y) (stuck : ∀ b, ¬ outer.Step a b) :
    ¬ ∀ {a : outer.Term} {x y : inner.Term}, rel a x → inner.Step x y → ∃ b, outer.Step a b ∧ rel b y := by
  intro forth
  obtain ⟨b, moved, -⟩ := forth related step
  exact stuck b moved

variable {outer : GSLT.{uO}} {inner : GSLT.{uI}} {target : GSLT.{uT}}

/-- **A weak correspondence carried along a functional bisimulation of its source.** The potential of the given
correspondence does not depend on the source state. -/
def alongBisimulation (C : WeakCorrespondence inner target) (B : SourceBisimulation outer inner)
    (potential : target.Term → ℕ) (uniform : ∀ x t, C.potential x t = potential t) :
    WeakCorrespondence outer target where
  related a t := ∃ x, B.rel a x ∧ C.related x t
  shows a t := ∃ x, B.rel a x ∧ C.shows x t
  shows_unique := by
    rintro a b t ⟨x, onA, showsX⟩ ⟨y, onB, showsY⟩
    obtain rfl := C.shows_unique showsX showsY
    exact B.functional onA onB
  potential _ t := potential t
  readStep := by
    rintro a t t' ⟨x, onA, related⟩ stepped
    rcases C.readStep related stepped with ⟨related', lower⟩ | ⟨y, sourceStep, related', shows'⟩
    · rw [uniform, uniform] at lower
      exact .inl ⟨⟨x, onA, related'⟩, lower⟩
    · obtain ⟨b, outerStep, onB⟩ := B.forth onA sourceStep
      exact .inr ⟨b, outerStep, ⟨y, onB, related'⟩, ⟨y, onB, shows'⟩⟩
  forward := by
    rintro a b t ⟨x, onA, related⟩ stepped
    obtain ⟨y, innerStep, onB⟩ := B.back onA stepped
    obtain ⟨t₁, t₂, run, fires, related', shows'⟩ := C.forward related innerStep
    refine ⟨t₁, t₂, Relation.ReflTransGen.mono (fun s s' silent => ?_) t t₁ run, fires, ⟨y, onB, related'⟩,
      ⟨y, onB, shows'⟩⟩
    have lower := silent.2.2
    rw [uniform, uniform] at lower
    exact ⟨silent.1, ⟨x, onA, silent.2.1⟩, lower⟩

/-- What the carried correspondence relates. -/
theorem alongBisimulation_related (C : WeakCorrespondence inner target) (B : SourceBisimulation outer inner)
    (potential : target.Term → ℕ) (uniform : ∀ x t, C.potential x t = potential t) {a : outer.Term}
    {t : target.Term} :
    (alongBisimulation C B potential uniform).related a t ↔ ∃ x, B.rel a x ∧ C.related x t :=
  Iff.rfl

/-- What the carried correspondence shows. -/
theorem alongBisimulation_shows (C : WeakCorrespondence inner target) (B : SourceBisimulation outer inner)
    (potential : target.Term → ℕ) (uniform : ∀ x t, C.potential x t = potential t) {a : outer.Term}
    {t : target.Term} :
    (alongBisimulation C B potential uniform).shows a t ↔ ∃ x, B.rel a x ∧ C.shows x t :=
  Iff.rfl

#print axioms alongBisimulation
#print axioms not_forth_of_forgotten_step

end Mettapedia.GSLT.Compilation.Hosting.Soup
