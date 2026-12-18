module

public import Mettapedia.GSLT.Core.IndOperational
public import Mettapedia.GSLT.Core.ProofRelevantGSLT

/-!
# Realizing the span of step occurrences

A forward action on events can identify proofs and introduce new steps
in a larger language. At a filtered colimit its events are identified
precisely upon eventual equality of the events themselves. Equality
of their source and target alone does not suffice.

The endpoints of an event descend to the operational colimit. The
resulting fibres are sound and exhaustive evidence for its reductions.
A change of presentation by an ind-isomorphism gives a bijection on
each fibre, without requiring any individual stage map to be invertible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents descend descendIso canonical ι_descend)
open Mettapedia.GSLT.ProofRelevant (ProofRelevantGSLT ExactTranslation)
open OperationalColimits (inject inject_along Term theory realization transport
  transport_inject reduction_iff_has_stage_reduction)

universe u v

variable {C : Type v} [Category.{u} C]

structure EventSpan (D : C ⥤ OperationalTheory.{u}) where
  events : C ⥤ Type u
  endpoints : ∀ i, events.obj i → (D.obj i).theory.Term × (D.obj i).theory.Term
  natural : ∀ {i j : C} (f : i ⟶ j) e,
    endpoints j (events.map f e) =
      Prod.map (D.map f).mapTerm (D.map f).mapTerm (endpoints i e)
  covers : ∀ i x y, (∃ e, endpoints i e = (x,y)) ↔ (D.obj i).theory.Step x y

namespace EventSpan

noncomputable section

variable {D E : C ⥤ OperationalTheory.{u}} (S : EventSpan D) (X : IndDiagram C)

abbrev Event := colimit (X.F ⋙ S.events)

def atStage (i : X.I) (p : S.events.obj (X.F.obj i)) : S.Event X :=
  colimit.ι (X.F ⋙ S.events) i p

theorem representative (e : S.Event X) :
    ∃ i p, S.atStage X i p = e :=
  Types.jointly_surjective _ (colimit.isColimit (X.F ⋙ S.events)) e

theorem equal_iff {i j : X.I} (a : S.events.obj (X.F.obj i)) (b : S.events.obj (X.F.obj j)) :
    S.atStage X i a = S.atStage X j b ↔
      ∃ (k : X.I) (f : i ⟶ k) (g : j ⟶ k), S.events.map (X.F.map f) a = S.events.map (X.F.map g) b :=
  Types.FilteredColimit.colimit_eq_iff (X.F ⋙ S.events)

def endpointCone : Cocone (X.F ⋙ S.events) where
  pt := Term (X.F ⋙ D) × Term (X.F ⋙ D)
  ι :=
    { app := fun i => TypeCat.ofHom fun p =>
        Prod.map (inject (X.F ⋙ D) i) (inject (X.F ⋙ D) i) (S.endpoints (X.F.obj i) p)
      naturality := by
        intro i j f
        apply ConcreteCategory.hom_ext
        intro p
        change Prod.map (inject (X.F ⋙ D) j) (inject (X.F ⋙ D) j)
            (S.endpoints _ (S.events.map (X.F.map f) p)) =
          Prod.map (inject (X.F ⋙ D) i) (inject (X.F ⋙ D) i) (S.endpoints _ p)
        rw [S.natural]
        exact Prod.ext (inject_along (X.F ⋙ D) f _).symm (inject_along (X.F ⋙ D) f _).symm }

def boundary : S.Event X → Term (X.F ⋙ D) × Term (X.F ⋙ D) :=
  colimit.desc (X.F ⋙ S.events) (S.endpointCone X)

theorem boundary_at (i : X.I) (p : S.events.obj (X.F.obj i)) :
    S.boundary X (S.atStage X i p) =
      Prod.map (inject (X.F ⋙ D) i) (inject (X.F ⋙ D) i) (S.endpoints _ p) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (S.endpointCone X) i) p

def realized : ProofRelevantGSLT where
  theory := theory (X.F ⋙ D)
  steps :=
    { Evidence := fun x y => {e : S.Event X // S.boundary X e = (x,y)}
      erases_iff := by
        intro x y
        refine Iff.trans ?_ (reduction_iff_has_stage_reduction (X.F ⋙ D)).symm
        constructor
        · rintro ⟨⟨e,ends⟩⟩
          obtain ⟨i,p,rfl⟩ := S.representative X e
          rw [S.boundary_at] at ends
          let p₀ := S.endpoints (X.F.obj i) p
          exact ⟨i,p₀.1,p₀.2,congrArg Prod.fst ends,congrArg Prod.snd ends,
            (S.covers _ _ _).mp ⟨p,rfl⟩⟩
        · rintro ⟨i,u,v,rfl,rfl,step⟩
          obtain ⟨p,ends⟩ := (S.covers (X.F.obj i) u v).mpr step
          exact ⟨⟨S.atStage X i p,by rw [S.boundary_at,ends];rfl⟩⟩ }

variable {X} {Y Z : IndDiagram C}

/-- The event carried by a general ind-morphism. -/
def carry (f : X.value ⟶ Y.value) : S.Event X → S.Event Y :=
  descend S.events (canonical _ X) (canonical _ Y) f

theorem carry_at {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a) (p : S.events.obj (X.F.obj i)) :
    S.carry f (S.atStage X i p) = S.atStage Y j (S.events.map a p) :=
  ConcreteCategory.congr_hom (ι_descend S.events (canonical _ X) (canonical _ Y) h) p

theorem carry_id (p : S.Event X) : S.carry (𝟙 X.value) p = p :=
  ConcreteCategory.congr_hom (IndDiagram.descend_id S.events (canonical _ X)) p

theorem carry_comp (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value) (p : S.Event X) :
    S.carry (f ≫ g) p = S.carry g (S.carry f p) :=
  ConcreteCategory.congr_hom
    (IndDiagram.descend_comp S.events (canonical _ X) (canonical _ Y) (canonical _ Z) f g) p

theorem boundary_carry (f : X.value ⟶ Y.value) (e : S.Event X) :
    S.boundary Y (S.carry f e) =
      Prod.map (transport D f).mapTerm (transport D f).mapTerm (S.boundary X e) := by
  obtain ⟨i,p,rfl⟩ := S.representative X e
  obtain ⟨j,a,h⟩ := IndDiagram.exists_rep f i
  rw [S.carry_at h,S.boundary_at,S.boundary_at,S.natural]
  exact Prod.ext (transport_inject D h _).symm (transport_inject D h _).symm

def onFibre (f : X.value ⟶ Y.value) {x y : Term (X.F ⋙ D)}
    (p : (S.realized X).steps.Evidence x y) :
    (S.realized Y).steps.Evidence ((transport D f).mapTerm x) ((transport D f).mapTerm y) :=
  ⟨S.carry f p.val,by rw [S.boundary_carry,p.property];rfl⟩

section Comparison

variable (T : EventSpan E)
  (states : (⟨theory (X.F ⋙ D)⟩ : OperationalTheory) ≅ ⟨theory (Y.F ⋙ E)⟩)
  (occurrences : S.Event X ≃ T.Event Y)
  (aligned : ∀ p, T.boundary Y (occurrences p) =
    Prod.map states.hom.mapTerm states.hom.mapTerm (S.boundary X p))

include aligned in
def fibres (x y : Term (X.F ⋙ D)) :
    (S.realized X).steps.Evidence x y ≃
      (T.realized Y).steps.Evidence (states.hom.mapTerm x) (states.hom.mapTerm y) := by
  have inv (z) : states.inv.mapTerm (states.hom.mapTerm z) = z :=
    congrArg (fun f : OperationalTranslation (theory (X.F ⋙ D)) (theory (X.F ⋙ D)) =>
      f.mapTerm z) states.hom_inv_id
  have inj := Function.LeftInverse.injective (show Function.LeftInverse states.inv.mapTerm
      states.hom.mapTerm from inv)
  apply occurrences.subtypeEquiv
  intro p
  rw [aligned]
  exact ⟨fun h => congrArg (Prod.map states.hom.mapTerm states.hom.mapTerm) h,
    fun h => Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))⟩

include aligned in
def compare : ExactTranslation (S.realized X) (T.realized Y) where
  mapTerm := states.hom.mapTerm
  mapEquiv := states.hom.mapEquiv
  mapEvidence := fun {x y} p => fibres S T states occurrences aligned x y p
  liftEvidence := by
    intro x z e
    have right : states.hom.mapTerm (states.inv.mapTerm z) = z :=
      congrArg (fun f : OperationalTranslation (theory (Y.F ⋙ E)) (theory (Y.F ⋙ E)) =>
        f.mapTerm z) states.inv_hom_id
    exact ⟨_,(fibres S T states occurrences aligned x (states.inv.mapTerm z)).symm
      ⟨e.1,e.2.trans (congrArg (fun t => (states.hom.mapTerm x,t)) right.symm)⟩,⟨⟨right⟩⟩⟩
  evidenceEquiv := fibres S T states occurrences aligned
  evidenceEquiv_agrees _ _ _ := rfl

end Comparison

def change (e : X.value ≅ Y.value) : ExactTranslation (S.realized X) (S.realized Y) :=
  S.compare S (descendIso D (realization D X) (realization D Y) e)
    (descendIso S.events (canonical _ X) (canonical _ Y) e).toEquiv
    (S.boundary_carry e.hom)

def cofinal (X : IndDiagram C) {J : Type u} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] :
    ExactTranslation (S.realized (X.reindex p)) (S.realized X) :=
  S.change (X.reindexIso p)

theorem cofinal_at (X : IndDiagram C) {J : Type u} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] (j : J) (e : S.events.obj (X.F.obj (p.obj j))) :
    S.carry (X.reindexIso p).hom (S.atStage (X.reindex p) j e) = S.atStage X (p.obj j) e := by
  rw [S.carry_at (X.reindex_rep p j)]
  erw [S.events.map_id]
  rfl

/-- A natural correspondence of occurrences and their endpoints is
enough for the exact comparison of the realized proof systems. -/
def comparison (T : EventSpan E) (states : D ≅ E) (occurrences : S.events ≅ T.events)
    (aligned : ∀ i p, T.endpoints i (occurrences.hom.app i p) =
      Prod.map (states.hom.app i).mapTerm (states.hom.app i).mapTerm (S.endpoints i p))
    (X : IndDiagram C) : ExactTranslation (S.realized X) (T.realized X) := by
  let A := IndDiagram.mapDiagram D X
  let B := IndDiagram.mapDiagram E X
  let t := descendIso (𝟭 _) (realization (𝟭 _) A) (realization (𝟭 _) B)
    (IndDiagram.mapNatIso states X)
  let u := Functor.isoWhiskerLeft X.F occurrences
  let w := HasColimit.isoOfNatIso u
  refine S.compare T t w.toEquiv ?_
  intro e
  obtain ⟨i,p,rfl⟩ := S.representative X e
  have atEvent : w.toEquiv (S.atStage X i p) =
      T.atStage X i (occurrences.hom.app (X.F.obj i) p) :=
    ConcreteCategory.congr_hom (HasColimit.ι_isoOfNatIso_hom u i) p
  rw [atEvent,T.boundary_at,S.boundary_at,aligned]
  have atTerm (x : (D.obj (X.F.obj i)).theory.Term) :
      t.hom.mapTerm (inject (X.F ⋙ D) i x) =
        inject (X.F ⋙ E) i ((states.hom.app _).mapTerm x) :=
    transport_inject (𝟭 _) (IndDiagram.mapNat_rep states.hom X i) x
  exact Prod.ext (atTerm _).symm (atTerm _).symm

#print axioms realized
#print axioms equal_iff
#print axioms onFibre
#print axioms comparison
#print axioms cofinal
#print axioms cofinal_at

end

end EventSpan
end Mettapedia.GSLT.IndexedOperational
