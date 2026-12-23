module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ServiceProjections
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.LawPreservation
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictRules
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RulePlans

/-!
# Finite checks for structural permissions

For constructor renamings, direct projections and congruence fields
are checked in the source telescope. They specialize at every instance.
A second result covers maps expanding and erasing actions when no
position, service or premise consumes the original step.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments IndCompiler.Contextual
open Motion (Query)

variable {A B : Program} {a : ActionOf A B} {h : Hop}

def structuralChecks (a : ActionOf A B) :=
  projection a && keepsLaws a && fieldImages a &&
    projected a && positionImages a

theorem structural_services (parsed : action h A B = some a.val) (yes : structuralChecks a) :
    StrictServices a := by
  simp only [structuralChecks,Bool.and_eq_true] at yes
  obtain ⟨⟨⟨⟨rename,laws⟩,fields⟩,services⟩,positions⟩ := yes
  refine ⟨⟨?_,(of_projection parsed rename).shows laws,at_field fields⟩,?_⟩
  · intro x i j ps granted
    obtain ⟨s,here,used⟩ := (A.provider_iff .modulo ..).mp granted
    obtain ⟨ts,l,r,source⟩ := projected_only services (List.mem_of_getElem? here)
    simp [Service.supports,Service.picks,source] at used
  · intro k x y inside
    cases k with
    | inl i =>
      obtain ⟨j,seen,_⟩ := at_position positions inside
      exact ⟨.inl j,seen⟩
    | inr i =>
      obtain ⟨j,seen⟩ := projection_at services inside
      exact ⟨.inr j,seen⟩

/-- This only tests paths in premise position. A rule conclusion can
still take one step to a path of arbitrary length. -/
def noPathInputs (A : Program) :=
  (List.finRange A.root.source.sites.length).all fun i =>
    let r := A.root.atIndex i
    (r.premises ids r.telescope []).children.all fun q =>
      match q.goal with | .path .. => false | _ => true

theorem independent_inputs (noPaths : noPathInputs A) (i : A.root.Index) :
    PremiseDomains a i := by
  intro ps written p mem
  apply supplies_other
  intro x y same
  subst p
  have none := List.all_eq_true.mp noPaths i (List.mem_finRange _)
  dsimp only at none
  rw [written] at none
  have goal : Motion.Sequent.mk _ (A.root.atIndex i).telescope [] (.path x y) ∈
      (Motion.requests ps ids (A.root.atIndex i).telescope []).children := by
    simp only [Motion.requests,Motion.together,Motion.Tasks.all,List.mem_flatMap,List.mem_map]
    exact ⟨_,⟨_,⟨_,mem,rfl⟩,rfl⟩,List.mem_singleton.mpr (by simp [Motion.requirements_at_ids])⟩
  cases List.all_eq_true.mp none _ goal

def isolated (A : Program) := A.services.isEmpty && A.source.sites.all (fun s => (position s).isNone)

theorem no_child (quiet : isolated A) (k : Program.Key) {x y : Query A.root} :
    A.child k x ≠ some y := by
  obtain ⟨services,positions⟩ := Bool.and_eq_true_iff.mp quiet
  intro child
  cases k with
  | inl =>
    obtain ⟨s,_,here,p,_,_,_⟩ := A.at_position child
    have inactive := List.all_eq_true.mp positions _ (List.mem_of_getElem? here)
    simp [p] at inactive
  | inr => simp [Program.child,List.isEmpty_iff.mp services] at child

theorem local_checks (parsed : action h A B = some a.val) (yes : structuralChecks a)
    (quiet : isolated A) (noPaths : noPathInputs A) :
    Permissions a ∧ ∀ i, PremiseDomains a i :=
  ⟨⟨(structural_services parsed yes).toServices,fun k _ _ child _ => (no_child quiet k child).elim⟩,
    independent_inputs noPaths⟩

#print axioms structural_services
#print axioms local_checks

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
