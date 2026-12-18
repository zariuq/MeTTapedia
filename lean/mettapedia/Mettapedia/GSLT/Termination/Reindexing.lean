module

public import Mettapedia.GSLT.Termination.Filtered
public import Mettapedia.GSLT.Termination.Covers
public import Mettapedia.GSLT.Core.IndOperational
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Stability under change of representative and cofinal reindexing

* **Change of representative.** Termination properties of the realization are properties of
  classes. A class has a representative at every later stage (`weaklyNormalizing_along`,
  `stronglyNormalizing_along`, `diverges_along`), and a relation that holds at one pair of
  representatives holds after transport at every other pair
  (`StagewiseCorrespondence.related_eventually`).
* **Cofinal reindexing.** For a filtered presentation of ind-objects and a final functor into its
  index category, the realization of the reindexed presentation is related to the original one by
  a step cover with an inverse, sending the class of a state at `j` to its class at `p j`
  (`reindex_transport_inject`). Weak and strong normalization and divergence agree there
  (`reindex_weaklyNormalizing_iff`, `reindex_stronglyNormalizing_iff`, `reindex_diverges_iff`).
* **Compilers on presentations.** A correspondence at every object of the presentation category,
  natural in its maps (`NaturalCorrespondence`), induces a stagewise correspondence on every
  filtered presentation (`NaturalCorrespondence.onDiagram`). Reindexing along a final functor
  changes neither the induced relation (`reindex_related_iff`, `reindex_related_iff_classes`) nor
  its termination exactness (`reindex_terminationExact_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.Reindexing

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Termination.Filtered
open Mettapedia.GSLT.Ultrainfinite (StepCover)
open Mettapedia.CategoryTheory (IndDiagram)

universe u w uA uA' uB uB'

/-! ## Change of representative -/

section Representatives

variable {J : Type u} [SmallCategory J] (D : J ⥤ OperationalTheory.{u}) {j k : J} (f : j ⟶ k)
  (x : (D.obj j).theory.Term)

theorem weaklyNormalizing_along :
    WeaklyNormalizing (theory D) (inject D j x) ↔
      WeaklyNormalizing (theory D) (inject D k ((D.map f).mapTerm x)) := by
  rw [inject_along D f x]

theorem stronglyNormalizing_along :
    StronglyNormalizing (theory D) (inject D j x) ↔
      StronglyNormalizing (theory D) (inject D k ((D.map f).mapTerm x)) := by
  rw [inject_along D f x]

theorem diverges_along :
    Diverges (theory D) (inject D j x) ↔ Diverges (theory D) (inject D k ((D.map f).mapTerm x)) := by
  rw [inject_along D f x]

end Representatives

/-! ## Exactness along bijective step covers -/

/-- Termination exactness is unchanged when both systems are replaced along surjective step covers
that match the relations. -/
theorem terminationExact_transfer {A' : GSLT.{uA'}} {A : GSLT.{uA}} {B' : GSLT.{uB'}}
    {B : GSLT.{uB}} {φ : A'.Term → A.Term} {ψ : B'.Term → B.Term}
    (coverA : StepCover A' A φ) (coverB : StepCover B' B ψ)
    (surjectiveA : Function.Surjective φ) (surjectiveB : Function.Surjective ψ)
    {related' : A'.Term → B'.Term → Prop} {related : A.Term → B.Term → Prop}
    (relatedIff : ∀ x y, related' x y ↔ related (φ x) (ψ y)) :
    TerminationExact related' ↔ TerminationExact related := by
  constructor
  · intro exact'
    constructor
    · intro x' y' here
      obtain ⟨x, rfl⟩ := surjectiveA x'
      obtain ⟨y, rfl⟩ := surjectiveB y'
      exact (weaklyNormalizing_iff_of_cover coverA x).symm.trans
        ((exact'.weak ((relatedIff x y).mpr here)).trans (weaklyNormalizing_iff_of_cover coverB y))
    · intro x' y' here
      obtain ⟨x, rfl⟩ := surjectiveA x'
      obtain ⟨y, rfl⟩ := surjectiveB y'
      exact (stronglyNormalizing_iff_of_cover coverA x).symm.trans
        ((exact'.strong ((relatedIff x y).mpr here)).trans (stronglyNormalizing_iff_of_cover coverB y))
  · intro exact
    constructor
    · intro x y here
      exact (weaklyNormalizing_iff_of_cover coverA x).trans
        ((exact.weak ((relatedIff x y).mp here)).trans (weaklyNormalizing_iff_of_cover coverB y).symm)
    · intro x y here
      exact (stronglyNormalizing_iff_of_cover coverA x).trans
        ((exact.strong ((relatedIff x y).mp here)).trans (stronglyNormalizing_iff_of_cover coverB y).symm)

/-! ## Cofinal reindexing -/

section Cofinal

variable {C : Type w} [Category.{u} C] (F : C ⥤ OperationalTheory.{u}) (X : IndDiagram C)
  {J : Type u} [SmallCategory J] [IsFiltered J] (p : J ⥤ X.I) [p.Final]

/-- The comparison of realizations sends the class at `j` to the class at `p j`. -/
theorem reindex_transport_inject (j : J) (x : (F.obj (X.F.obj (p.obj j))).theory.Term) :
    (transport F (X.reindexIso p).hom).mapTerm (inject ((X.reindex p).F ⋙ F) j x) =
      inject (X.F ⋙ F) (p.obj j) x := by
  have h := transport_inject F (X.reindex_rep p j) x
  erw [F.map_id] at h
  exact h

theorem reindex_transport_surjective :
    Function.Surjective (transport F (X.reindexIso p).hom).mapTerm :=
  fun y => ⟨_, inverse_term F (X.reindexIso p).symm y⟩

theorem reindex_transport_injective :
    Function.Injective (transport F (X.reindexIso p).hom).mapTerm := by
  intro x y same
  rw [← inverse_term F (X.reindexIso p) x, ← inverse_term F (X.reindexIso p) y, same]

theorem reindex_weaklyNormalizing_iff (j : J) (x : (F.obj (X.F.obj (p.obj j))).theory.Term) :
    WeaklyNormalizing (theory ((X.reindex p).F ⋙ F)) (inject _ j x) ↔
      WeaklyNormalizing (theory (X.F ⋙ F)) (inject _ (p.obj j) x) := by
  rw [← reindex_transport_inject F X p j x]
  exact weaklyNormalizing_iff_of_cover (iso_cover F (X.reindexIso p)) _

theorem reindex_stronglyNormalizing_iff (j : J) (x : (F.obj (X.F.obj (p.obj j))).theory.Term) :
    StronglyNormalizing (theory ((X.reindex p).F ⋙ F)) (inject _ j x) ↔
      StronglyNormalizing (theory (X.F ⋙ F)) (inject _ (p.obj j) x) := by
  rw [← reindex_transport_inject F X p j x]
  exact stronglyNormalizing_iff_of_cover (iso_cover F (X.reindexIso p)) _

theorem reindex_diverges_iff (j : J) (x : (F.obj (X.F.obj (p.obj j))).theory.Term) :
    Diverges (theory ((X.reindex p).F ⋙ F)) (inject _ j x) ↔
      Diverges (theory (X.F ⋙ F)) (inject _ (p.obj j) x) := by
  rw [← reindex_transport_inject F X p j x]
  exact diverges_iff_of_cover (iso_cover F (X.reindexIso p)) _

end Cofinal

/-! ## Compilers on presentations -/

/-- **A correspondence at every object, natural in maps**: a compiler on presentations. -/
structure NaturalCorrespondence {C : Type w} [Category.{u} C] (F F' : C ⥤ OperationalTheory.{u}) where
  component : ∀ c, OperationalCorrespondence (F.obj c).theory (F'.obj c).theory
  natural : ∀ {c d : C} (f : c ⟶ d) {a : (F.obj c).theory.Term} {t : (F'.obj c).theory.Term},
    (component c).related a t → (component d).related ((F.map f).mapTerm a) ((F'.map f).mapTerm t)

namespace NaturalCorrespondence

variable {C : Type w} [Category.{u} C] {F F' : C ⥤ OperationalTheory.{u}}
  (K : NaturalCorrespondence F F')

/-- The stagewise correspondence induced on a filtered presentation. -/
def onDiagram (X : IndDiagram C) : StagewiseCorrespondence (X.F ⋙ F) (X.F ⋙ F') where
  stage i := K.component (X.F.obj i)
  natural f := K.natural (X.F.map f)

variable (X : IndDiagram C) {J : Type u} [SmallCategory J] [IsFiltered J] (p : J ⥤ X.I) [p.Final]

/-- **Reindexing along a final functor does not change the induced relation** at representatives
of one stage. -/
theorem reindex_related_iff {i : J} (a : (F.obj (X.F.obj (p.obj i))).theory.Term)
    (t : (F'.obj (X.F.obj (p.obj i))).theory.Term) :
    (K.onDiagram (X.reindex p)).Related (inject ((X.reindex p).F ⋙ F) i a)
        (inject ((X.reindex p).F ⋙ F') i t) ↔
      (K.onDiagram X).Related (inject (X.F ⋙ F) (p.obj i) a) (inject (X.F ⋙ F') (p.obj i) t) := by
  constructor
  · rintro ⟨i', a', t', sameA, sameT, here⟩
    refine ⟨p.obj i', a', t', ?_, ?_, here⟩
    · have mapped := congrArg (transport F (X.reindexIso p).hom).mapTerm sameA
      rwa [reindex_transport_inject, reindex_transport_inject] at mapped
    · have mapped := congrArg (transport F' (X.reindexIso p).hom).mapTerm sameT
      rwa [reindex_transport_inject, reindex_transport_inject] at mapped
  · rintro ⟨k, a', t', sameA, sameT, here⟩
    obtain ⟨i'', ⟨g⟩⟩ := ((Functor.final_iff_of_isFiltered p).mp ‹p.Final›).1 k
    have there := K.natural (X.F.map g) here
    refine ⟨i'', (F.map (X.F.map g)).mapTerm a', (F'.map (X.F.map g)).mapTerm t', ?_, ?_, there⟩
    · apply reindex_transport_injective F X p
      rw [reindex_transport_inject, reindex_transport_inject, ← sameA]
      exact (inject_along (X.F ⋙ F) g a').symm
    · apply reindex_transport_injective F' X p
      rw [reindex_transport_inject, reindex_transport_inject, ← sameT]
      exact (inject_along (X.F ⋙ F') g t').symm

/-- The same for arbitrary classes, through the comparisons. -/
theorem reindex_related_iff_classes (x : Term ((X.reindex p).F ⋙ F))
    (y : Term ((X.reindex p).F ⋙ F')) :
    (K.onDiagram (X.reindex p)).Related x y ↔
      (K.onDiagram X).Related ((transport F (X.reindexIso p).hom).mapTerm x)
        ((transport F' (X.reindexIso p).hom).mapTerm y) := by
  obtain ⟨i, a, rfl⟩ := term_from_stage ((X.reindex p).F ⋙ F) x
  obtain ⟨j, t, rfl⟩ := term_from_stage ((X.reindex p).F ⋙ F') y
  obtain ⟨k, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs i j
  rw [inject_along ((X.reindex p).F ⋙ F) f a, inject_along ((X.reindex p).F ⋙ F') g t,
    reindex_transport_inject, reindex_transport_inject]
  exact K.reindex_related_iff X p _ _

/-- **Reindexing along a final functor does not change termination exactness.** -/
theorem reindex_terminationExact_iff :
    TerminationExact (A := theory ((X.reindex p).F ⋙ F)) (B := theory ((X.reindex p).F ⋙ F'))
        (K.onDiagram (X.reindex p)).Related ↔
      TerminationExact (A := theory (X.F ⋙ F)) (B := theory (X.F ⋙ F')) (K.onDiagram X).Related :=
  terminationExact_transfer (iso_cover F (X.reindexIso p)) (iso_cover F' (X.reindexIso p))
    (reindex_transport_surjective F X p) (reindex_transport_surjective F' X p)
    (K.reindex_related_iff_classes X p)

end NaturalCorrespondence

#print axioms weaklyNormalizing_along
#print axioms terminationExact_transfer
#print axioms reindex_transport_inject
#print axioms reindex_weaklyNormalizing_iff
#print axioms reindex_stronglyNormalizing_iff
#print axioms reindex_diverges_iff
#print axioms NaturalCorrespondence.reindex_related_iff
#print axioms NaturalCorrespondence.reindex_related_iff_classes
#print axioms NaturalCorrespondence.reindex_terminationExact_iff

end Mettapedia.GSLT.Termination.Reindexing
