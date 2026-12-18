module

public import Mettapedia.GSLT.Scope.Holonomy
public import Mettapedia.GraphTheory.Representation.SourceAmalgamation

/-!
# Preserving the actual translations when sharing records

A family over each component is weaker than a single chart for a connected
system, and stronger than choosing one compatible value in each source.
Even if the fibres happen to be equal, an actual route may permute them.
Record sharing must respect these particular maps, not just the existence
of some isomorphisms between the endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.RouteDescent

open Relation

universe u v w

variable {X : Type u} (S : ViewSystem.{u,v,w} X)
  {R : X → X → Prop} (covers : ∀ i j, Nonempty (S.Edge i j) ↔ R i j)

include covers in
theorem connected {i j : X} : Nonempty (S.Walk i j) ↔ EqvGen R i j := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl _
    | forward e _ ih => exact .trans _ _ _ (.rel _ _ ((covers _ _).mp ⟨e⟩)) ih
    | backward e _ ih => exact .trans _ _ _ (.symm _ _ (.rel _ _ ((covers _ _).mp ⟨e⟩))) ih
  · intro h
    induction h with
    | rel _ _ e =>
      obtain ⟨a⟩ := (covers _ _).mpr e
      exact ⟨.forward a (.nil _)⟩
    | refl => exact ⟨.nil _⟩
    | symm _ _ _ ih => exact ih.map ViewSystem.Walk.reverse
    | trans _ _ _ _ _ first last =>
      obtain ⟨p⟩ := first
      exact last.map p.append

noncomputable def pick {i j : X} (h : EqvGen R i j) : S.Walk i j :=
  Classical.choice ((connected S covers).mpr h)

/-- Preserve each supplied map on the original witness, including loops. -/
def Honors (d : DescentDatum (EqvGen.setoid R) S.View) : Prop :=
  ∀ ⦃i j⦄ (p : S.Walk i j) (x : S.View i),
    d.transport ((connected S covers).mp ⟨p⟩) x = S.transport p x

noncomputable def descend (ok : S.TrivialHolonomy) :
    DescentDatum (EqvGen.setoid R) S.View where
  transport h := S.transport (pick S covers h)
  transport_refl {x} h a :=
    ok (pick S covers (show EqvGen R x x from h)) a
  transport_trans h k a := by
    have independent : S.PathIndependent := (S.trivialHolonomy_iff_pathIndependent).mp ok
    rw [← ViewSystem.transport_append]
    exact independent _ _ a

theorem honors_descend (ok : S.TrivialHolonomy) : Honors S covers (descend S covers ok) :=
  fun _ _ _ a => (S.trivialHolonomy_iff_pathIndependent.mp ok) _ _ a

theorem honors_iff :
    (∃ d : DescentDatum (EqvGen.setoid R) S.View, Honors S covers d) ↔ S.TrivialHolonomy := by
  constructor
  · rintro ⟨d, honors⟩ i p a
    rw [← honors p a]
    exact d.transport_refl _ _
  · intro ok
    exact ⟨descend S covers ok, honors_descend S covers ok⟩

/-- On witnessed components the descended action is forced, including
between objects not joined by a single declared arrow. -/
theorem unique_transport {d f : DescentDatum (EqvGen.setoid R) S.View}
    (hd : Honors S covers d) (hf : Honors S covers f)
    {i j : X} (e : EqvGen R i j) (a : S.View i) :
    d.transport e a = f.transport e a :=
  (hd (pick S covers e) a).trans (hf (pick S covers e) a).symm

section Instances

open Mettapedia.GraphTheory.Representation.SourceAmalgamation
open _root_.CategoryTheory

variable {I B : Type u} [Category.{u} B] {A : I → Type u} [∀ i, Category.{u} (A i)]
  {K : ∀ i, A i ⥤ B} {F : ∀ i, A i ⥤ Type u} (L : Links K F) {b : B}
  (V : ViewSystem.{u,v,u} (Ref K F b))
  (edges : ∀ p q, Nonempty (V.Edge p q) ↔ Equation L p q)

include edges in
theorem positions {p q : Ref K F b} :
    position L p = position L q ↔ Nonempty (V.Walk p q) :=
  (eq_iff L p q).trans (connected V edges).symm

open Mettapedia.TypeTheory.DependentFamilyObserverFactorization

/-- A dependent interpretation on the shared carrier, with its given
changes of witness along the links. -/
noncomputable def share (edges : ∀ p q, Nonempty (V.Edge p q) ↔ Equation L p q)
    (ok : V.TrivialHolonomy) :
    FamilyFactorization (position L) V.View where
  targetFamily := Quot.lift (fun p =>
    (descend V edges ok).factorization.targetFamily
      (Quotient.mk (EqvGen.setoid (Equation L)) p))
    (fun p q e => congrArg (descend V edges ok).factorization.targetFamily
      (Quotient.sound (EqvGen.rel p q e)))
  identify := (descend V edges ok).factorization.identify

end Instances

namespace Controls

open Twisted

theorem path_ok :
    ∃ d : DescentDatum (EqvGen.setoid (fun i j => Nonempty (PathEdge i j))) path.View,
      Honors path (R := fun i j => Nonempty (PathEdge i j)) (fun _ _ => Iff.rfl) d :=
  (honors_iff path _).mpr pathGluing.trivialHolonomy

/-- All fibres are Bool, hence an ordinary family exists. It is the
prescribed action on these fibres which cannot be erased. -/
theorem cycle_fails :
    ¬ ∃ d : DescentDatum (EqvGen.setoid (fun i j => Nonempty (CycleEdge i j))) twisted.View,
      Honors twisted (R := fun i j => Nonempty (CycleEdge i j)) (fun _ _ => Iff.rfl) d := by
  intro h
  have move := (honors_iff twisted _).mp h cycle true
  exact Bool.false_ne_true (holonomy_moves.symm.trans move)

end Controls
end Mettapedia.GSLT.Scope.RouteDescent
