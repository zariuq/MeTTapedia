module

public import Mettapedia.CategoryTheory.IndFactorization
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofIndObservations

/-!
# When the proof-table projection is an isomorphism

The projection is always monic. It recovers the full ind-object
precisely when each original stage maps to finitely many occurrences
at some later stage. No bound has to work for the whole diagram.
In particular, an infinite stage can be allowed in such a presentation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.FinitePowerset.Selection (lift_pair)

noncomputable section

open scoped Classical

variable {X Y : IndDiagram Family} (D : Fragments X) (E : Fragments Y)

theorem projection_mono : Mono D.project.hom := by
  apply (IndDiagram.mono_iff _).mpr
  intro A g h eq
  obtain ⟨s,a,rfl⟩ := D.underlying.factor g
  obtain ⟨t,b,rfl⟩ := D.underlying.factor h
  erw [Category.assoc,← D.project_at s,Category.assoc (f := Ind.yoneda.map b),
    ← D.project_at t,← Category.assoc,← Category.assoc (f := Ind.yoneda.map b),
    ← Functor.map_comp,← Functor.map_comp] at eq
  obtain ⟨k,u,v,same⟩ := (X.eq_iff ..).mp eq
  obtain ⟨xs,first,last,rfl,rfl⟩ := lift_pair (P := X.F ⋙ declared) (s := s) (t := t) u v
  apply (D.underlying.eq_iff _ _).mpr
  refine ⟨⟨k,xs⟩,first,last,Arrow.ext (funext fun p => D.injective ⟨k,xs⟩ ?_)⟩
  have reached := congrArg (fun r => Arrow.pick r p) same
  exact (D.sent first (a.pick p)).trans (reached.trans (D.sent last (b.pick p)).symm)

/-- Test a single stage map independently of the size of its domain. -/
theorem lifts {A : Family} {j : X.I} (a : A ⟶ X.F.obj j)
    (finite : (Set.range a.pick).Finite) :
    ∃ h : Ind.yoneda.obj A ⟶ D.underlying.value,
      h ≫ D.project.hom = Ind.yoneda.map a ≫ X.ι j := by
  let s : Index X := ⟨j,finite.toFinset⟩
  let lift (p : A.Original) : (D.table s).family.Original :=
    (D.display j).position _ (a.pick p) (finite.mem_toFinset.mpr ⟨_,rfl⟩)
  have read (p : A.Original) : D.name s (lift p) = a.pick p := (D.display j).at_name ..
  have licensed : ∃ m, Acts m lift := by
    obtain ⟨m,acts⟩ := a.valid
    refine ⟨m,fun p => ?_⟩
    change m.carries _ ((X.F.obj j).entry (D.name s (lift p)).val)
    rw [read]
    exact acts p
  let leg : A ⟶ D.underlying.F.obj s := ⟨lift,licensed⟩
  have same : leg ≫ D.inclusion s = a := Arrow.ext (funext read)
  refine ⟨Ind.yoneda.map leg ≫ D.underlying.ι s,?_⟩
  erw [Category.assoc,← D.project_at s,← Category.assoc,← Functor.map_comp,same]

def FiniteImages (X : IndDiagram Family) :=
  ∀ i : X.I, ∃ (j : X.I) (r : i ⟶ j), (Set.range (X.F.map r).pick).Finite

theorem finite_slots (T : Table.Object) : Finite T.family.Original := by
  let _ : Finite T.family.Name := inferInstanceAs (Finite (Fin T.size))
  infer_instance

theorem iso_iff : IsIso D.project.hom ↔ FiniteImages X := by
  let _ := D.projection_mono
  rw [IndDiagram.iso_iff_stages]
  constructor
  · intro each i
    obtain ⟨f,eq⟩ := each i
    obtain ⟨t,a,rfl⟩ := D.underlying.factor f
    erw [Category.assoc,← D.project_at t,← Category.assoc,← Functor.map_comp] at eq
    have same : Ind.yoneda.map (𝟙 (X.F.obj i)) ≫ X.ι i =
        Ind.yoneda.map (a ≫ D.inclusion t) ≫ X.ι t.base := by
      erw [Ind.yoneda.map_id,Category.id_comp]
      exact eq.symm
    obtain ⟨j,u,v,agreement⟩ := (X.eq_iff ..).mp same
    let _ : Finite (D.table t).family.Original := finite_slots (D.table t)
    refine ⟨j,u,(Set.finite_range (D.inclusion t ≫ X.F.map v).pick).subset ?_⟩
    rintro _ ⟨p,rfl⟩
    exact ⟨a.pick p,congrArg (fun z => Arrow.pick z p) agreement.symm⟩
  · intro finite i
    obtain ⟨j,r,small⟩ := finite i
    obtain ⟨h,ok⟩ := D.lifts _ small
    exact ⟨h,ok.trans (X.ι_naturality r)⟩

/-- All the represented tables of an arbitrary proof diagram cover
exactly its finite probes. -/
theorem universal (P : IndDiagram Table.Object)
    (f : (IndDiagram.mapDiagram Table.underlying P).value ⟶ X.value) :
    ∃! g : (IndDiagram.mapDiagram Table.underlying P).value ⟶ D.underlying.value,
      g ≫ D.project.hom = f := by
  let _ := D.projection_mono
  apply (IndDiagram.through_iff _ D.project.hom f).mpr
  intro i
  obtain ⟨j,a,rep⟩ := IndDiagram.exists_rep f i
  have _ : Finite ((IndDiagram.mapDiagram Table.underlying P).F.obj i).Original :=
    finite_slots (P.F.obj i)
  obtain ⟨h,eq⟩ := D.lifts a (Set.finite_range _)
  exact ⟨h,eq.trans rep⟩

#print axioms projection_mono
#print axioms iso_iff
#print axioms universal

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments
