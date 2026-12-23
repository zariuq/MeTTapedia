module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsBranches

/-!
# Exact domain of the typed split

The source and both receiving proof trees are individually readable
as soon as the ambient argument has the declared type. They describe
a single ordered transport exactly when the three actions also agree
on that argument. The same test applies to arbitrary ambient telescopes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef WellSorted
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment)
open Batch.Phase (direct front back)

open Native (Schedule)
open Native.Typed (rootOf)

variable {Γ : List TypeExpr} {σ : Assignment}

def sourceVisit (Γ : List TypeExpr) (σ : Assignment) : earlier.Visit :=
  visit Batch.source Γ (wrapped.specialize σ)

def earlyVisit (Γ : List TypeExpr) (σ : Assignment) : later.Visit :=
  visit Batch.target Γ (box .early (applyEarly (fill σ)))

def lateVisit (Γ : List TypeExpr) (σ : Assignment) : later.Visit :=
  visit Batch.target Γ (box .late (applyLate (fill σ)))

def targets (Γ : List TypeExpr) (σ : Assignment) :=
  [earlyVisit Γ σ,lateVisit Γ σ]

theorem root (Γ : List TypeExpr) (σ : Assignment) :
    rootOf (sourceVisit Γ σ) = wrapped.specialize σ := by
  rw [sourceVisit,(assigned σ).2]
  rfl

theorem steps (Γ : List TypeExpr) (σ : Assignment) :
    chosen.steps (rootOf (sourceVisit Γ σ)) =
      [rootOf (earlyVisit Γ σ),rootOf (lateVisit Γ σ)] := by
  rw [root,exact_steps]
  rfl

theorem invert {E : Engine.RelationEnv} {c : Call} (seen : (visit E Γ c).observed) :
    Typed Γ c.start ∧ Typed Γ c.finish := by
  obtain ⟨tr,_⟩ := seen
  exact TypedOccurrences.Step.typed (env := E) (l := entry.language)
    (sites := entry.installation.receiver.sites) (free := question.free) ⟨tr⟩

theorem source_iff : (sourceVisit Γ σ).observed ↔ Typed Γ (σ 0) := by
  constructor
  · intro seen
    exact (recover σ).1.mp (invert (E := Batch.source) (c := wrapped.specialize σ) seen).1
  · intro ok
    rw [sourceVisit,(assigned σ).2]
    exact (run_box .source ((filled σ).mpr ok)).observed

theorem targets_read (a : Typed Γ (σ 0)) :
    (earlyVisit Γ σ).observed ∧ (lateVisit Γ σ).observed := by
  have h := (filled σ).mpr a
  exact ⟨(run_box .early (receiver front h)).observed,
    (run_box .late (receiver back h)).observed⟩

theorem independent_iff :
    (sourceVisit Γ σ).observed ∧ (earlyVisit Γ σ).observed ∧ (lateVisit Γ σ).observed ↔
      Typed Γ (σ 0) :=
  ⟨fun h => source_iff.mp h.1,fun h => ⟨source_iff.mpr h,targets_read h⟩⟩

theorem chain (a : Typed Γ (σ 0)) :
    Schedule.Chain later question.free Γ T T
      (chosen.steps (rootOf (sourceVisit Γ σ))) (targets Γ σ) := by
  rw [steps]
  obtain ⟨first,last⟩ := targets_read a
  exact .cons (p := earlyVisit Γ σ) rfl first (.cons (p := lateVisit Γ σ) rfl last (.nil _))

theorem related_iff :
    Schedule.Related .rows chosen earlier later (rootOf (sourceVisit Γ σ)) ↔ Stable (σ 0) := by
  rw [root]
  exact Schedule.accepts_iff.symm.trans (exact_domain σ)

theorem carried_iff :
    Schedule.Carried .rows chosen .id (sourceVisit Γ σ) (targets Γ σ) ↔
      Typed Γ (σ 0) ∧ Stable (σ 0) := by
  constructor
  · intro h
    exact ⟨source_iff.mp h.1,related_iff.mp h.2.1⟩
  · rintro ⟨a,ok⟩
    refine ⟨source_iff.mpr a,related_iff.mpr ok,?_⟩
    rw [FreeTypeContext.map_id,FormationImages.types_id,mapTypeExpr_id,mapTypeExpr_id]
    exact chain a

theorem any_chain :
    (∃ qs : List later.Visit, Schedule.Carried .rows chosen .id (sourceVisit Γ σ) qs) ↔
      Typed Γ (σ 0) ∧ Stable (σ 0) := by
  constructor
  · rintro ⟨_,seen,sent,_⟩
    exact ⟨source_iff.mp seen,related_iff.mp sent⟩
  · exact fun h => ⟨_,carried_iff.mpr h⟩

theorem assignment_iff :
    Schedule.Carried .rows chosen .id (sourceVisit Γ σ) (targets Γ σ) ↔
      (∃ h : TypedBoundAssignment entry.language question.free [T] Γ, h.assignment = σ) ∧
        Stable (σ 0) := by
  rw [carried_iff,VerifiedAssignments.singleton]

def admissible (a : Typed Γ (σ 0)) (ok : Stable (σ 0)) : InputsAt Γ.length :=
  ⟨⟨σ,fun i hi => by
      have : i = 0 := by omega
      subst i
      exact a.isWellScopedAt⟩,ok⟩

#print axioms independent_iff
#print axioms carried_iff
#print axioms any_chain
#print axioms assignment_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
