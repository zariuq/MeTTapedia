module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitSubstitution

/-!
# One open derivation over every admissible assignment of SplitRequests

The exterior map, both phases and the two different child paths agree
exactly when their actions on the assigned ambient argument agree.
The receiving calls are obtained at the original ordinal positions.
The outer lambda remains intact when that argument is open.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open Native (Mark)
open Substitution (liftBVars liftBVars_zero)
open Batch.Phase (direct front back)

open ContextSubstitution (Assignment)
open Native.Scoped (Application prepare header requests)
open Structural (Event)

theorem under_pair (leg : Batch.Phase) (σ : Assignment) :
    (image leg).plan.term (fill σ) = fill ((image leg).plan.term ∘ σ) := by
  have act := (image leg).binder σ 1 argument
  exact act

theorem stable_iff (σ : Assignment) : Stable (fill σ) ↔ Stable (σ 0) := by
  have eq : chosen.term = (image direct).plan.term := rfl
  simp only [Stable,applyEarly,applyLate,eq,under_pair]
  simp [fill,(Substitution.liftBVars_injective 0 1).eq_iff]

theorem exact_domain (σ : Assignment) :
    Schedule.accepts .rows chosen Batch.source entry.language Batch.target entry.language
      (wrapped.specialize σ) ↔ Stable (σ 0) := (domain σ).trans (stable_iff σ)

abbrev InputsAt (m : Nat) := {σ : Context 1 m // Stable (σ.val 0)}

variable {m : Nat}

def data (δ : InputsAt m) := fill δ.val.val

theorem data_stable (δ : InputsAt m) : Stable (data δ) := (stable_iff _).mpr δ.property

theorem available (δ : InputsAt m) :
    header .rows chosen Batch.source entry.language Batch.target entry.language
      (job.specialize δ.val.val) = some (3,record .source (data δ)) := by
  rw [(assigned δ.val.val).1]
  exact local_job (data_stable δ)

theorem early_family (m : Nat) :
    ∃ slots : List (InputsAt m → Call),
      (∀ δ, slots.map (· δ) = [single .early (applyEarly (data δ)),apart .early]) ∧
      Open Batch.target entry.language (requests slots)
        (fun δ => (branch .early (applyEarly (data δ))).claim) := by
  obtain ⟨slots,replay,proof⟩ := Native.Scoped.open_phase
    (fun δ : InputsAt m => δ.val) (fun _ => 3) (fun δ => record .source (data δ)) prepared.1
    available (p := f) List.mem_cons_self
  refine ⟨slots,fun δ => (replay δ).symm,?_⟩
  simp only [fun (σ : Assignment) => (assigned σ).1,first_branch] at proof
  exact proof

theorem late_family (m : Nat) :
    ∃ slots : List (InputsAt m → Call),
      (∀ δ, slots.map (· δ) = [single .late (applyLate (data δ))]) ∧
      Open Batch.target entry.language (requests slots)
        (fun δ => (branch .late (applyLate (data δ))).claim) := by
  obtain ⟨slots,replay,proof⟩ := Native.Scoped.open_phase
    (fun δ : InputsAt m => δ.val) (fun _ => 3) (fun δ => record .source (data δ)) prepared.1
    available (p := g) (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨slots,fun δ => (replay δ).symm,?_⟩
  simp only [fun (σ : Assignment) => (assigned σ).1,last_branch] at proof
  exact proof

theorem discharge (δ : InputsAt m) :
    Schedule.Related .rows chosen earlier later (branch .source (data δ)) ∧
    ∀ d ∈ chosen.phases, Event.program later (d.send (branch .source (data δ))).event := by
  have sent := Native.Scoped.commit (A := earlier) (B := later)
    (fun δ : InputsAt m => δ.val) (fun _ => 3) (fun δ => record .source (data δ))
    rfl prepared.1 available δ (children (data_stable δ))
  rw [(assigned δ.val.val).1] at sent
  exact sent

theorem outer (δ : InputsAt m) :
    header .rows chosen Batch.source entry.language Batch.target entry.language
      (wrapped.specialize δ.val.val) = some (0,[[.step (branch .source (data δ))]]) := by
  rw [(assigned δ.val.val).2]
  exact local_box (data_stable δ)

theorem issued (δ : InputsAt m) :
    Schedule.Related .rows chosen earlier later (wrapped.specialize δ.val.val) ∧
    ∀ d ∈ chosen.phases, Event.program later (d.send (wrapped.specialize δ.val.val)).event := by
  apply Native.Scoped.commit (A := earlier) (B := later)
    (fun δ : InputsAt m => δ.val) (fun _ => 0) (fun δ => [[.step (branch .source (data δ))]])
    rfl prepared.2 outer δ
  intro n ms atN j c atJ
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? atN)
  rw [List.mem_singleton.mp (show c ∈ [branch .source (data δ)] from List.mem_of_getElem? atJ)]
  exact (discharge δ).1

theorem path (δ : InputsAt m) :
    ∃ path : Block later (chosen.term (wrapped.specialize δ.val.val).start)
        (chosen.term (wrapped.specialize δ.val.val).finish),
      Native.Route.display path.val =
        [(box .early (applyEarly (data δ))).event,(box .late (applyLate (data δ))).event] ∧
      path.val.pathLength _ = 2 := by
  have h := (issued δ).1
  refine ⟨Schedule.block h,?_,(Schedule.events h).2⟩
  rw [(Schedule.events h).1,exact_steps]
  rfl

#print axioms exact_domain
#print axioms early_family
#print axioms late_family
#print axioms discharge
#print axioms issued
#print axioms path

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob
