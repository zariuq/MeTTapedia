module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsChoices
public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsObjects
public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsBound

/-!
# Two finite checks for the open split

A term without explicit substitutions can be checked at level zero
even in the raw schema language. For ordinary objects the existing
admission check additionally validates binder metadata and rules out
open collection tails. Its result characterizes typed transport with
all six endpoints in the declared open object carrier.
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

open VerifiedAssignments (object templates term_sorted)
open Substitution (noExplicitSubst)

theorem at_zero (plain : noExplicitSubst (σ 0)) :
    check Γ σ 0 ↔ Schedule.Carried .rows chosen .id (sourceVisit Γ σ) (targets Γ σ) := by
  rw [check,Bool.and_eq_true,exact_domain,VerifiedAssignments.at_zero plain,carried_iff]
  exact and_comm

abbrev Sorted (Γ : List TypeExpr) (x : Pattern) :=
  OpenPatternWellSorted entry.language question.free Γ T x

def Endpoints (Γ : List TypeExpr) (c : Call) :=
  Sorted Γ c.start ∧ Sorted Γ c.finish

def admit (Γ : List TypeExpr) (σ : Assignment) : Bool :=
  checkOpenPatternWellSorted entry.language question.free Γ T (σ 0) &&
  Schedule.accepts .rows chosen Batch.source entry.language Batch.target entry.language
    (wrapped.specialize σ)

theorem sorted_iff {p : Pattern} :
    Sorted Γ p ↔ Typed Γ p ∧ object p :=
  ⟨fun h => ⟨h.1,Bool.and_eq_true_iff.mpr ⟨h.2.2.1,h.2.1⟩⟩,
    fun h => ⟨h.1,(Bool.and_eq_true_iff.mp h.2).2,(Bool.and_eq_true_iff.mp h.2).1,
      h.1.isWellScopedAt⟩⟩

theorem templates_pass (l : Batch.Phase) : templates (images l) := by
  cases l <;> decide +kernel

theorem image_sorted (l : Batch.Phase) {p : Pattern} (h : Sorted Γ p) :
    Sorted Γ ((image l).plan.term p) :=
  term_sorted (signatures_pass (images l) (by cases l <;> simp)) (templates_pass l) h

theorem fill_sorted : Sorted (T::Γ) (fill σ) ↔ Sorted Γ (σ 0) := by
  rw [sorted_iff,sorted_iff,filled]
  simp [fill,object,isObjectPattern,isObjectPatternList,Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList]

theorem box_object (l : Leg) (u : Pattern) :
    object (box l u).start = object u ∧ object (box l u).finish = object u := by
  cases l <;>
    simp [box,branch,Batch.enclosed,Batch.grouped,params,atom,v,Batch.b,Batch.sealedA,Batch.a,
      object,isObjectPattern,isObjectPatternList,Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList]

theorem box_sorted (l : Leg) {u : Pattern} :
    Endpoints Γ (box l u) ↔ Sorted (T::Γ) u := by
  rw [Endpoints,sorted_iff,sorted_iff,sorted_iff,(box_typed l).1,(box_typed l).2,
    (box_object l u).1,(box_object l u).2,and_self]

theorem source_sorted : Endpoints Γ (wrapped.specialize σ) ↔ Sorted Γ (σ 0) := by
  rw [(assigned σ).2,box_sorted,fill_sorted]

theorem targets_sorted (a : Sorted Γ (σ 0)) :
    ∀ c ∈ chosen.steps (wrapped.specialize σ), Endpoints Γ c := by
  rw [exact_steps]
  have ok := fill_sorted.mpr a
  intro c mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact (box_sorted .early).mpr (image_sorted front ok)
  · rw [List.mem_singleton.mp m]
    exact (box_sorted .late).mpr (image_sorted back ok)

theorem admit_iff : admit Γ σ ↔ Sorted Γ (σ 0) ∧ Stable (σ 0) := by
  rw [admit,Bool.and_eq_true,checkOpenPatternWellSorted_eq_true_iff,exact_domain]

theorem endpoints_iff :
    admit Γ σ ↔
      Schedule.Carried .rows chosen .id (sourceVisit Γ σ) (targets Γ σ) ∧
      Endpoints Γ (wrapped.specialize σ) ∧
      ∀ c ∈ chosen.steps (wrapped.specialize σ), Endpoints Γ c := by
  rw [admit_iff,carried_iff,source_sorted]
  exact ⟨fun ⟨a,s⟩ => ⟨⟨a.1,s⟩,a,targets_sorted a⟩,fun h => ⟨h.2.1,h.1.2⟩⟩

#print axioms at_zero
#print axioms image_sorted
#print axioms endpoints_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
