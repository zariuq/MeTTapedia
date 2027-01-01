module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedScopedEvidence

/-!
# Every admitted native proof determines its capture annotations

The construction works unchanged under presentation, equation and
explicit representative policies. No well-scoping or preservation
premise is needed to extract the annotations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

variable {E : RelationEnv} {L : LanguageDef.Source}

mutual
theorem recorded {policy : InternalBoundaryPolicy} {x y : Pattern} {w : Witness}
    (d : Nat) (ok : StepValid E L x w y policy) :
    ∃ t, record L d w = some t := by
  cases ok with
  | rule site _ h _ | equationalRule site _ h _ | presentedRule site _ h _ =>
    obtain ⟨_,seen⟩ := recordedList d h
    simp [record,site,seen]
termination_by sizeOf w

theorem recordedList {policy : InternalBoundaryPolicy} {s : Frame} {bs z : Bindings}
    {ps : List Premise} {ws : List Witness} (d : Nat) (ok : PremisesValid E L s bs ps ws z policy) :
    ∃ ts, recordList L d s ps ws = some ts := by
  cases ok with
  | nil | equationalNil | presentedNil => exact ⟨[],rfl⟩
  | cons h t | equationalCons h t | presentedCons h t =>
    obtain ⟨_,seen⟩ := recordedOne d h
    obtain ⟨_,more⟩ := recordedList d t
    simp [recordList,seen,more]
termination_by sizeOf ws

theorem recordedOne {policy : InternalBoundaryPolicy} {s : Frame} {bs z : Bindings}
    {p : Premise} {w : Witness} (d : Nat) (ok : PremiseValid E L s bs p w z policy) :
    ∃ t, recordOne L d s p w = some t := by
  cases ok with
  | base h _ => simp [recordOne,h]
  | equationalFreshness | equationalQuery | presentedFreshness | presentedQuery =>
    exact ⟨_,rfl⟩
  | step h _ next _ _ | equationalStep h _ _ next _ _ _ | presentedStep h _ _ next _ _ _ =>
    obtain ⟨_,seen⟩ := recorded (d + schematic.level s p) next
    simp [recordOne,h,guard,seen]
  | forAll _ h | equationalForAll _ h | presentedForAll _ h =>
    obtain ⟨_,seen⟩ := recordedMembers d h
    simp [recordOne,seen]
termination_by sizeOf w

theorem recordedMembers {policy : InternalBoundaryPolicy} {s : Frame} {bs : Bindings}
    {name : String} {xs : List Pattern} {p : Premise} {ws : List Witness} (d : Nat) (ok : ForAllValid E L s bs name p xs ws policy) :
    ∃ ts, recordMembers L d s p ws = some ts := by
  cases ok with
  | nil | equationalNil | presentedNil => exact ⟨[],rfl⟩
  | cons h t | equationalCons h t | presentedCons h t =>
    obtain ⟨_,seen⟩ := recordedOne d h
    obtain ⟨_,more⟩ := recordedMembers d t
    simp [recordMembers,seen,more]
termination_by sizeOf ws
end

theorem annotated {policy : InternalBoundaryPolicy} {a : Call} (h : StepValid E L a.start a.proof a.finish policy) :
    ∃ t, annotate L a = some t ∧ t.erase = a := by
  obtain ⟨w,ok⟩ := recorded a.depth h
  have observed : annotate L a = some (Application.mk a.depth a.start w a.finish) := by
    simp [annotate,ok]
  exact ⟨_,observed,erase_annotate observed⟩

#print axioms annotated

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
