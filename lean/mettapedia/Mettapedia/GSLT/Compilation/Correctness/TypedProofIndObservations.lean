module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofIndRecovery
public import Mettapedia.CategoryTheory.IndRealization
public import Mettapedia.GSLT.Core.IndModal

/-!
# Naturality and observations of typed proof families

Compiling an arbitrarily indexed diagram commutes with the operational
action of every ind-morphism. It can identify arrows that agree on all
realized occurrences. This is precisely the equality seen by the finite
tables. The comparison with the source is an isomorphism of operational
systems, so both adjoint modalities transport across that comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational (OperationalTheory OperationalTranslation)
open IndexedOperational.OperationalColimits (realization transport transport_inject term_from_stage inject)
open ProofRelevant (ExactTranslation)

noncomputable section

variable {X Y : IndDiagram Family} (D : Fragments X) (E : Fragments Y)

theorem maps_iff (f g : X.value ⟶ Y.value) :
    D.compile E f = D.compile E g ↔ replay.carry f = replay.carry g := by
  constructor
  · intro eq
    funext p
    obtain ⟨q,rfl⟩ := D.slots.surjective p
    erw [← D.natural_events E,← D.natural_events E,eq]
  · intro eq
    apply Table.carry_injective
    funext p
    apply E.slots.injective
    erw [D.natural_events E,D.natural_events E,eq]

theorem operational_square (f : X.value ⟶ Y.value) :
    transport (Table.underlying ⋙ emitted) (D.compile E f) ≫ E.recovers.systems.hom =
      D.recovers.systems.hom ≫ transport emitted f := by
  have mapped := IndDiagram.descend_mapHom Table.underlying emitted
    (realization emitted) (D.compile E f)
  let r := realization emitted
  let a := IndDiagram.mapHom Table.underlying (D.compile E f)
  have joined :
      IndDiagram.descend emitted (r D.underlying) (r E.underlying) a ≫
        IndDiagram.descend emitted (r E.underlying) (r Y) E.project.hom =
      IndDiagram.descend emitted (r D.underlying) (r X) D.project.hom ≫
        IndDiagram.descend emitted (r X) (r Y) f := by
    rw [← IndDiagram.descend_comp,← IndDiagram.descend_comp]
    exact congrArg (IndDiagram.descend emitted (r D.underlying) (r Y)) (D.square E f)
  exact (congrArg (· ≫ E.recovers.systems.hom) mapped.symm).trans joined

def systems :
    (⟨(original.realized X).theory⟩ : OperationalTheory) ≅
      ⟨(Table.events.realized D.diagram).theory⟩ :=
  IndDiagram.realizeIso (realization source) (realization emitted) comparison X ≪≫
    D.recovers.systems.symm

theorem natural_systems (f : X.value ⟶ Y.value) :
    transport source f ≫ E.systems.hom =
      D.systems.hom ≫ transport (Table.underlying ⋙ emitted) (D.compile E f) := by
  have eq : transport emitted f ≫ E.recovers.systems.inv =
      D.recovers.systems.inv ≫ transport (Table.underlying ⋙ emitted) (D.compile E f) := by
    apply (cancel_mono E.recovers.systems.hom).mp
    erw [Category.assoc, E.recovers.systems.inv_hom_id,Category.comp_id,
      Category.assoc,D.operational_square E f,← Category.assoc,
      D.recovers.systems.inv_hom_id,Category.id_comp]
  let a := IndDiagram.realize (realization source) (realization emitted) comparison.hom
  have stage : transport source f ≫ a Y = a X ≫ transport emitted f :=
    IndDiagram.realize_natural (realization source) (realization emitted) comparison.hom f
  change transport source f ≫ (a Y ≫ E.recovers.systems.inv) =
    (a X ≫ D.recovers.systems.inv) ≫ _
  erw [← Category.assoc,stage,Category.assoc,eq,Category.assoc]
  rfl

/-- The state used by the evidence transfer is precisely the state
at which the operational comparison tests a formula. -/
theorem aligned (x : (original.realized X).theory.Term) :
    D.systems.hom.mapTerm x = D.compilation.mapTerm x := by
  obtain ⟨i,u,rfl⟩ := term_from_stage (X.F ⋙ source) x
  let a := IndDiagram.realize (realization source) (realization emitted) comparison.hom X
  have reached : a.mapTerm (inject (X.F ⋙ source) i u) = inject (X.F ⋙ emitted) i u :=
    congrArg (fun r : source.obj (X.F.obj i) ⟶ (realization emitted X).cocone.pt => r.mapTerm u)
      (IndDiagram.ι_realize (realization source) (realization emitted) comparison.hom X i)
  have read : (exactAt X).mapTerm (inject (X.F ⋙ source) i u) = inject (X.F ⋙ emitted) i u :=
    transport_inject (𝟭 _) (IndDiagram.mapNat_rep comparison.hom X i) u
  exact congrArg D.recovers.systems.inv.mapTerm (reached.trans read.symm)

/-- Pullback of behavioral predicates along the same operational
isomorphism. No coverage of an arbitrary forward-only map is assumed. -/
def predicates := OperationalTheory.predicates D.systems

variable {J : Type} [SmallCategory J] [IsFiltered J] (p : J ⥤ X.I)

def reindex : Fragments (X.reindex p) := ⟨fun j => D.display (p.obj j)⟩

def cofinal [p.Final] :
    ExactTranslation (Table.events.realized (D.reindex p).diagram)
      (Table.events.realized D.diagram) :=
  Table.events.change ((D.reindex p).change D (X.reindexIso p))

structure Input where
  growth : IndDiagram Family
  pieces : Fragments growth

abbrev Domain := InducedCategory (Ind Family) (fun d : Input => d.growth.value)

def compiler : Domain ⥤ Ind Table.Object where
  obj d := d.pieces.diagram.value
  map {d e} f := d.pieces.compile e.pieces f.hom
  map_id d := d.pieces.compile_id
  map_comp {d e k} f g := d.pieces.compile_comp e.pieces k.pieces f.hom g.hom

#print axioms maps_iff
#print axioms natural_systems
#print axioms aligned
#print axioms predicates
#print axioms cofinal
#print axioms compiler

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments
