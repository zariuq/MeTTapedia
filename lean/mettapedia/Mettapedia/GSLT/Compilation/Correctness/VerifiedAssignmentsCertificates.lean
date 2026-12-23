module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsControls
public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsDomainReceipts

/-!
# Checking a raw assignment with finite domain receipts

The schedule reads the actual source tree. The additional tape
supplies only the domain types at explicit substitutions. Each
successful check yields an eventual replay with the fixed middle
port. No domain enumeration is performed by this checker.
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

open VerifiedAssignments
open Substitution (noExplicitSubst)

def verify (Γ : List TypeExpr) (σ : Assignment) (ds : List TypeExpr) : Bool :=
  Schedule.accepts .rows chosen Batch.source entry.language Batch.target entry.language
    (wrapped.specialize σ) && Domains.accepts entry.language question.free Γ (σ 0) T ds

theorem verify_iff {ds : List TypeExpr} :
    verify Γ σ ds ↔ Stable (σ 0) ∧ Domains.accepts entry.language question.free Γ (σ 0) T ds := by
  rw [verify,Bool.and_eq_true,exact_domain]

theorem verify_empty :
    verify Γ σ [] ↔ noExplicitSubst (σ 0) ∧
      Schedule.Carried .rows chosen .id (sourceVisit Γ σ) (targets Γ σ) := by
  rw [verify_iff,Domains.empty_iff,carried_iff]
  exact ⟨fun ⟨s,a,b⟩ => ⟨a,b,s⟩,fun ⟨a,b,s⟩ => ⟨s,a,b⟩⟩

theorem receipts_iff :
    (∃ ds, verify Γ σ ds) ↔ Schedule.Carried .rows chosen .id (sourceVisit Γ σ) (targets Γ σ) := by
  simp only [verify_iff,exists_and_left,Domains.accepts_iff,carried_iff]
  exact and_comm

theorem verify_to_choices {ds : List TypeExpr} (h : verify Γ σ ds) :
    ds.length = Domains.width (σ 0) ∧ ∃ k, ∀ m ≥ k, targets Γ σ ∈ choices Γ σ m := by
  obtain ⟨stable,ok⟩ := verify_iff.mp h
  obtain ⟨len,typed⟩ := Domains.checked ok
  exact ⟨len,eventual typed stable⟩

theorem verify_pending (ds : List TypeExpr) : verify Γ pending ds ↔ ds = [T] := by
  have unique : ∀ us, verify Γ pending us → us = [T] := by
    intro us accepted
    have length : us.length = 1 := (verify_to_choices accepted).1
    obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp length
    have yes := (Bool.and_eq_true_iff.mp (verify_iff.mp accepted).2).2
    change Domains.read _ _ Γ (.subst (.bvar 0) Batch.a) T [s] = true at yes
    rw [Domains.read] at yes
    have body := Domains.sound (Bool.and_eq_true_iff.mp yes).1
    cases body with
    | bvar atSlot => rw [Option.some.inj (show some s = some T from atSlot)]
  constructor
  · exact unique ds
  · rintro rfl
    obtain ⟨us,h⟩ := receipts_iff.mpr (checked_iff.mp (hidden_domain (Γ := Γ)).2.1)
    exact unique us h ▸ h

def context := [TypeExpr.arrow T T,T,.arrow T (.arrow T T)]

def nested : Assignment := fun _ =>
  .subst (.subst (.bvar 0) (.bvar 2)) (.subst (.bvar 1) (.bvar 2))

theorem nested_iff (ds : List TypeExpr) :
    verify context nested ds ↔ ds = context := by
  rw [verify_iff,and_iff_right (show Stable (nested 0) from ⟨rfl,rfl⟩)]
  constructor
  · intro h
    have len : ds.length = 3 := (Domains.checked h).1
    obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | rest⟩⟩⟩ := ds <;> simp at len
    simp [Domains.accepts,Domains.width,Domains.read,nested,context] at h
    rw [← h.2.1,h.1.1,← h.2.2]
    rfl
  · rintro rfl
    rfl

theorem misordered :
    verify context nested context ∧
    ¬verify context nested [T,.arrow T T,.arrow T (.arrow T T)] ∧
    ¬verify context nested context.reverse ∧
    ¬verify context nested [T] ∧ ¬verify context nested (context ++ [T]) := by
  simp only [nested_iff]
  decide

#print axioms receipts_iff
#print axioms verify_to_choices
#print axioms verify_pending
#print axioms nested_iff
#print axioms misordered

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
