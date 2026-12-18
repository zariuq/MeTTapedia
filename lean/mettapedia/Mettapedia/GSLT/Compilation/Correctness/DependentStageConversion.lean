module

public import Mettapedia.GSLT.Compilation.Correctness.SharedStage
public import Mettapedia.GSLT.Compilation.Correctness.DependentSeparation

/-!
# Conversion at the endpoints of a typed stage

An empty collection can have two well-formed readings at different
indices. Its shape and its object syntax alone cannot decide whether a
conversion may connect the two states. A conversion of terms within
the guest language need not compute an index of the type theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open DependentFormation (rigid rigid_equality)

namespace SharedStage

variable {n : Nat} {A : SharedStage n} {x y : A.State}

/-- At fixed syntax the only remaining question, after shape, is
conversion in the actual formation theory. -/
theorem at_same_term (sort : x.sort = y.sort) (term : x.term = y.term) :
    A.Equiv x y ↔ A.Convertible x.ty y.ty := by
  refine ⟨fun h => h.2.1,fun h => ⟨sort,h,[],by simp,?_⟩⟩
  rw [term]

theorem rigid_indices (left : rigid x.ty) (right : rigid y.ty) (e : A.Equiv x y) :
    x.ty = y.ty :=
  rigid_equality (R := rules A.reading.language.entry) rfl
    (EmptyRootConversion.churchRosser _ rfl LevelTower.headEq_symmetric)
    left right (.conversion e.2.1)

/-- In particular, adding intermediate representatives cannot cross
between distinct rigid indices. -/
theorem no_chain (left : rigid x.ty) (right : rigid y.ty) (apart : x.ty ≠ y.ty) :
    ¬ Relation.ReflTransGen A.Equiv x y := by
  intro path
  apply apart
  refine rigid_indices left right ?_
  clear left right apart
  induction path with
  | refl => exact A.equiv_iseqv.refl _
  | tail _ e ih => exact A.equiv_iseqv.trans ih e

theorem starts_at_visit (step : A.Step x y) :
    ∃ i : A.program.Visit, x.sort = i.result.formation.input := by
  obtain ⟨s,t,before,direct,_⟩ := step
  obtain ⟨v,z,_⟩ := (A.directStep_iff_event _ _).mp direct
  obtain ⟨vs,ran,_⟩ := z.checked
  have root {m : Nat} {P : TypedFirings.Program m} {judge Γ a b left right w ids}
      (proof : TypedFirings.Fires P judge Γ a b left w right ids) :
      ∃ i : P.Site, a = (P.formation i).input := by
    cases proof with
    | rule i => exact ⟨i,rfl⟩
  obtain ⟨i,start⟩ := root ran
  exact ⟨i,before.1.trans start⟩

end SharedStage

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport
