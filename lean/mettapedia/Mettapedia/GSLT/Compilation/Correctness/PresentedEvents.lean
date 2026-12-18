module

public import Mettapedia.GSLT.Core.FilteredEventComparisons
public import Mettapedia.GSLT.Compilation.Correctness.PresentedDiagrams

/-!
# Finite words realizing comparisons of proof events

An equation of occurrence classes, or a shared endpoint of two
histories, first holds at some common stage. Finitely many such
requirements can use a single family of words that also witnesses
the selected index equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Presentation

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational (OperationalTheory EventSpan)

universe u v w

variable {C : Type u} [Category.{0} C] {D : C ⥤ OperationalTheory.{0}}
    (span : EventSpan D)

theorem coincidence (X : IndDiagram C) {i j : X.I}
    (p : span.events.obj (X.F.obj i)) (r : span.events.obj (X.F.obj j)) (query : EventSpan.Test) :
    query.holds span (span.atStage X i p) (span.atStage X j r) ↔
      ∃ k, ∃ a : i ⟶ k, ∃ b : j ⟶ k,
        query.here span (span.events.map (X.F.map a) p) (span.events.map (X.F.map b) r) := by
  rw [query.projected span,Types.FilteredColimit.colimit_eq_iff]
  exact exists_congr fun _ => exists_congr fun a => exists_congr fun b =>
    query.carried span (X := X) a b p r

variable {J : Type} [SmallCategory J] [DecidableEq J] (R : Presentation J)

theorem events (free : R.Free) (certs : R.Supported) (F : J ⥤ C) (law : R.Respects F)
    {S : Finset J} {links : List Nat} (good : R.Inside S links)
    {V : Type v} {E : Type w} [Finite V] [Finite E]
    (origin : V → J) (inside : ∀ i, origin i ∈ S)
    (xs : ∀ i, span.events.obj (F.obj (origin i)))
    (src dst : E → V) (query : E → EventSpan.Test) :
    let X := R.diagram free certs F law
    let atSource := fun i => span.atStage X (R.project.obj (origin i)) (xs i)
    (∀ e, (query e).holds span (atSource (src e)) (atSource (dst e))) ↔
      ∃ k w r, R.Certified S links k w r ∧ ∀ e,
        (query e).here span
          (span.events.map (F.map (r _ (inside (src e)))) (xs (src e)))
          (span.events.map (F.map (r _ (inside (dst e)))) (xs (dst e))) := by
  intro X atSource
  constructor
  · intro facts
    let _ := Fintype.ofFinite V
    let stage (i : V) : X.I := R.project.obj (origin i)
    obtain ⟨k,u,_,all⟩ := span.together X stage id xs [] src dst query
    obtain ⟨l,w,r,h,proof,same⟩ := R.align free certs good origin inside u
    refine ⟨l,w,r,proof,fun i => ?_⟩
    have exactAt := (all _ h i).mp (facts i)
    dsimp only [EventSpan.later,id] at exactAt
    erw [same,same] at exactAt
    exact exactAt
  · rintro ⟨k,w,r,_,all⟩ i
    exact (coincidence span X (i := R.project.obj (origin (src i))) (j := R.project.obj (origin (dst i)))
      (xs (src i)) (xs (dst i)) (query i)).mpr ⟨R.project.obj k,R.project.map (r _ (inside (src i))),
        R.project.map (r _ (inside (dst i))),all i⟩

#print axioms coincidence
#print axioms events

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Presentation
