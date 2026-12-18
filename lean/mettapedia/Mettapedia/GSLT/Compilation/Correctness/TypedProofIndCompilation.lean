module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofSelections

/-!
# Compiling ind-morphisms into maps of proof tables

Restrict each source leg to a finite selection. Choose the receiving
stage independently for each such selection. Their eventual agreement
uses the original ind-morphism, with no functor relating the shapes
of the presentations. Representatives can be recovered by finite
codes through the diagram reader.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

noncomputable section

open scoped Classical

variable {X Y Z : IndDiagram Family} (D : Fragments X) (E : Fragments Y) (F : Fragments Z)

def mark (s : Index X) := Ind.yoneda.map (D.inclusion s) ≫ X.ι s.base

theorem receive_at {B : Table.Object} (s : Index X) (a : B ⟶ D.table s) :
    D.receive s a = Ind.yoneda.map a.hom ≫ D.mark s := by
  rw [receive,Functor.map_comp,Category.assoc]
  rfl

theorem follows {s t : Index X} (r : s ⟶ t) :
    Ind.yoneda.map (D.system.map r).hom ≫ D.mark t = D.mark s := by
  erw [← D.receive_at,receive,D.natural,Functor.map_comp,Category.assoc,X.ι_naturality]
  rfl

theorem receiving (f : X.value ⟶ Y.value) (s : Index X) :
    ∃ (t : Index Y) (a : D.table s ⟶ E.table t), E.receive t a = D.mark s ≫ f := by
  obtain ⟨j,g,rep⟩ := IndDiagram.exists_rep f s.base
  let t : Index Y := ⟨j,Mettapedia.CategoryTheory.FinitePowerset.map g.pick (members s)⟩
  have inside : ∀ p ∈ members s, g.pick p ∈ members t :=
    fun p h => (Mettapedia.CategoryTheory.FinitePowerset.mem_map ..).mpr ⟨p,h,rfl⟩
  refine ⟨t,D.part E g inside,?_⟩
  rw [receive,D.included,Functor.map_comp,Category.assoc,mark,Category.assoc]
  exact congrArg (Ind.yoneda.map (D.inclusion s) ≫ ·) rep

def legs (f : X.value ⟶ Y.value) : IndDiagram.Family D.diagram E.diagram where
  stage s := (D.receiving E f s).choose
  leg s := (D.receiving E f s).choose_spec.choose
  commutes {s t} r := by
    apply (E.receive_iff ..).mp
    erw [E.receive_comp,(D.receiving E f t).choose_spec.choose_spec,
      (D.receiving E f s).choose_spec.choose_spec,← Category.assoc]
    exact congrArg (· ≫ f) (D.follows r)

def compile (f : X.value ⟶ Y.value) := (D.legs E f).hom

theorem represents_iff (f : X.value ⟶ Y.value) (s : Index X) (t : Index Y)
    (a : D.table s ⟶ E.table t) :
    IndDiagram.Represents (D.compile E f) s t a ↔ E.receive t a = D.mark s ≫ f := by
  refine (((D.legs E f).rep s).iff a).trans ?_
  erw [← E.receive_iff (s := t) (t := (D.legs E f).stage s) a ((D.legs E f).leg s)]
  exact iff_of_eq (congrArg (E.receive t a = ·) (D.receiving E f s).choose_spec.choose_spec)

theorem compile_id : D.compile D (𝟙 X.value) = 𝟙 D.diagram.value := by
  apply IndDiagram.hom_ext
  intro s
  have yes : IndDiagram.Represents (D.compile D (𝟙 X.value)) s s (𝟙 _) := by
    apply (D.represents_iff ..).mpr
    change Ind.yoneda.map (𝟙 _ ≫ _) ≫ _ = _
    rw [Category.id_comp,Category.comp_id]
    rfl
  exact yes.symm.trans (IndDiagram.represents_id D.diagram s)

theorem compile_comp (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value) :
    D.compile F (f ≫ g) = D.compile E f ≫ E.compile F g := by
  apply IndDiagram.hom_ext
  intro s
  obtain ⟨t,a,ha⟩ := IndDiagram.exists_rep (D.compile E f) s
  obtain ⟨u,b,hb⟩ := IndDiagram.exists_rep (E.compile F g) t
  have yes : IndDiagram.Represents (D.compile F (f ≫ g)) s u (a ≫ b) := by
    apply (D.represents_iff ..).mpr
    erw [F.receive_comp,(E.represents_iff F g _ _ _).mp hb,← Category.assoc,
      ← E.receive_at,(D.represents_iff E f _ _ _).mp ha,Category.assoc]
  exact yes.symm.trans (ha.comp hb)

theorem square (f : X.value ⟶ Y.value) :
    IndDiagram.mapHom Table.underlying (D.compile E f) ≫ E.project.hom =
      D.project.hom ≫ f := by
  apply IndDiagram.hom_ext
  intro s
  obtain ⟨t,a,rep⟩ := IndDiagram.exists_rep (D.compile E f) s
  exact ((rep.map Table.underlying).comp (E.project_at t)).symm.trans
    (((D.represents_iff E f s t a).mp rep).trans
      ((congrArg (· ≫ f) (D.project_at s)).trans (Category.assoc _ _ _)))

theorem reads (f : X.value ⟶ Y.value) (s : Index X) :
    ∃ (t : Index Y) (a : D.table s ⟶ E.table t) (k : Nat) (h : Table.Support a),
      IndDiagram.Represents (D.compile E f) s t a ∧
        Table.Code.trial (D.table s) (E.table t) k = some ⟨a,h⟩ := by
  obtain ⟨t,a,rep⟩ := IndDiagram.exists_rep (D.compile E f) s
  obtain ⟨k,h,ok⟩ := Table.Code.complete a
  exact ⟨t,a,k,h,rep,ok⟩

def change (e : X.value ≅ Y.value) : D.diagram.value ≅ E.diagram.value where
  hom := D.compile E e.hom
  inv := E.compile D e.inv
  hom_inv_id := by rw [← D.compile_comp,e.hom_inv_id,D.compile_id]
  inv_hom_id := by rw [← E.compile_comp,e.inv_hom_id,E.compile_id]

#print axioms represents_iff
#print axioms compile_id
#print axioms compile_comp
#print axioms square
#print axioms reads
#print axioms change

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments
