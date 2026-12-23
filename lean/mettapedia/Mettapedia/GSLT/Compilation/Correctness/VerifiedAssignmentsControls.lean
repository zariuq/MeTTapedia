module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsAdmission
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitControls

/-!
# Scope, typing, coherence and object controls

Changing the sort of one ambient slot does not change the scoped
proof. A lambda can be scoped and coherent at a base-sort slot.
Conversely a well-typed Step can fail coherence. Raw typing can
also retain a binder display name or a pending substitution that
the ordinary object carrier excludes.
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

theorem ambient_iff (i : Fin Γ.length) :
    admit Γ (ambient i).val.val ↔ Γ[i.val]? = some T := by
  rw [admit_iff]
  constructor
  · intro h
    have typed : Typed Γ (.bvar i.val) := h.1.1
    cases typed with
    | bvar atSlot => exact atSlot
  · intro atSlot
    exact ⟨sorted_iff.mpr ⟨.bvar atSlot,rfl⟩,(ambient i).property⟩

theorem same_scope :
    admit [T] (ambient (m := 1) ⟨0,by decide⟩).val.val ∧
    ¬admit [.arrow T T] (ambient (m := 1) ⟨0,by decide⟩).val.val := by
  rw [ambient_iff,ambient_iff]
  exact ⟨rfl,by decide⟩

def replaceB : Assignment := fun _ => Batch.b

theorem nonidentity :
    admit Γ replaceB ∧
    applyEarly (fill replaceB) = .apply "Pair" [.bvar 0,Batch.sealedA] ∧
    applyLate (fill replaceB) = .apply "Pair" [.bvar 0,Batch.sealedA] ∧
    applyEarly (fill replaceB) ≠ fill replaceB := by
  refine ⟨admit_iff.mpr ⟨sorted_iff.mpr ⟨nullary rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,?_⟩
  decide +kernel

def untyped : InputsAt 0 :=
  ⟨⟨fun _ => .lambda none (.bvar 0),fun _ _ => rfl⟩,rfl,rfl⟩

theorem untyped_refused :
    Schedule.Related .rows chosen earlier later (wrapped.specialize untyped.val.val) ∧
    ¬(sourceVisit [] untyped.val.val).observed ∧
    ¬∃ ports n qs, qs ∈ Schedule.choices .rows chosen .id later
      (sourceVisit [] untyped.val.val) ports n := by
  have bad : ¬Typed [] (untyped.val.val 0) := by
    intro h
    change HasType _ _ [] (.lambda none (.bvar 0)) (.base "T") at h
    cases h
  exact ⟨(issued untyped).1,fun h => bad (source_iff.mp h),
    fun h => bad (choices_iff.mp (any_choices.mp h)).1⟩

theorem typed_refused :
    (sourceVisit [] collision.val).observed ∧
    (earlyVisit [] collision.val).observed ∧ (lateVisit [] collision.val).observed ∧
    ¬∃ qs : List later.Visit, Schedule.Carried .rows chosen .id (sourceVisit [] collision.val) qs := by
  have a : Typed [] (collision.val 0) := (unary (label := "Step") rfl).mpr (nullary rfl)
  obtain ⟨s,e,l⟩ := independent_iff.mpr a
  exact ⟨s,e,l,fun h => refused.2.2 ((exact_domain _).mpr (any_chain.mp h).2)⟩

def displayed : Assignment := fun _ => .apply "Box" [.lambda (some "z") (.bvar 0)]

theorem displayed_refused :
    check Γ displayed 0 ∧ ¬admit Γ displayed := by
  have key : atName "Box" constructors = [("T",binder)] := rfl
  have a : Typed Γ (displayed 0) :=
    (VerifiedAssignments.constructor_iff ((parameters _).trans key) (by intros; simp [binder])).mpr
      (.cons trivial rfl (.lambda (.bvar rfl)) .nil)
  refine ⟨(at_zero (by rfl)).mpr (carried_iff.mpr ⟨a,rfl,rfl⟩),?_⟩
  intro h
  have canon := (admit_iff.mp h).1.2.1
  cases canon

def pending : Assignment := fun _ => .subst (.bvar 0) Batch.a

theorem hidden_domain :
    ¬check Γ pending 0 ∧ (∃ n, check Γ pending n) ∧ ¬admit Γ pending := by
  have typed : Typed Γ (pending 0) :=
    .subst (domain := T) (.bvar rfl) (nullary rfl)
  refine ⟨?_,checked_iff.mpr (carried_iff.mpr ⟨typed,rfl,rfl⟩),?_⟩
  · intro h
    have hit := (Bool.and_eq_true_iff.mp h).2
    change (OpenTypingSearch.typed entry.language question.free Γ
      (.subst (.bvar 0) Batch.a) T).run 0 = true at hit
    rw [OpenTypingSearch.typed] at hit
    simp only [OpenTypingSearch.Test.via,OpenTypingSearch.Test.guess,OpenTypingSearch.Test.among,
      OpenTypingSearch.Test.both,List.any_eq_true,Bool.and_eq_true] at hit
    obtain ⟨s,mem,slot,_⟩ := hit
    have type_at := (OpenTypingSearch.typed _ _ _ _ _).sound 0 slot
    have eq : s = TypeExpr.base "" := List.mem_singleton.mp mem
    subst s
    cases type_at with
    | bvar lookup => exact (by decide : TypeExpr.base "" ≠ T) (Option.some.inj lookup)
  · intro h
    have obj := (admit_iff.mp h).1.2.2.1
    cases obj

#print axioms ambient_iff
#print axioms same_scope
#print axioms nonidentity
#print axioms untyped_refused
#print axioms typed_refused
#print axioms displayed_refused
#print axioms hidden_domain

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
