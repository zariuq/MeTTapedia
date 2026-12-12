module

public import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit

/-!
# When an HE scope exit is an identity

An enclosing scope that protects every name of the reached binding
frame changes neither the marked value nor the saved classes. This
criterion concerns the actual frame, not merely the names in the value.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE

open Spec.Eval.Entry (Value)
open Mettapedia.Machines.ReadOnlyQuery (run run_map run_bind)

namespace RawBindingReadout

/-- A successful walk whose reads are all missing does not reopen any
mark, including when it is traversing a stored assignment. -/
theorem walk_of_missing (position : Position) (visited : List String) (read : Request → Reply)
    (term : Value) (absent : ∀ name ∈ atomVariables term.erase, read ⟨visited,name⟩ = .missing) :
    (run read (walk position visited term)).answer = some (term,false) := by
  induction term using Value.rec (motive_2 := fun terms =>
    (∀ name ∈ atomListVariables (terms.map Value.erase), read ⟨visited,name⟩ = .missing) →
    (run read (walkList position visited terms)).answer = some (terms,false)) with
  | symbol | grounded => rfl
  | var name =>
    have missing := absent name (by simp [Value.erase,atomVariables])
    simp [walk,consume,run,missing]
  | expression status children ih =>
    have readChildren := ih (by simpa only [Value.erase,atomVariables] using absent)
    simp only [walk,run_map,readChildren,Option.map_some,Bool.false_eq_true,ite_false]
  | nil => rfl
  | cons first later ihFirst ihLater =>
    rename_i covers
    have firstRead := ihFirst fun name member =>
      covers name (by simp only [List.map_cons,atomListVariables,List.mem_append]; exact .inl member)
    have laterRead := ihLater fun name member =>
      covers name (by simp only [List.map_cons,atomListVariables,List.mem_append]; exact .inr member)
    simp only [walkList,run_bind,firstRead,run_map,laterRead,Option.map_some,Bool.or_self]

@[simp] theorem materialize_empty (term : Value) : materialize [] term = term := by
  have missing (name : String) : resolve [] ⟨[],name⟩ = .missing :=
    (Resolves.missing (by simp) rfl).exact
  have seen := walk_of_missing .surface [] (resolve []) term (fun name _ => missing name)
  simp only [materialize,surface,run_map,seen,Bool.false_eq_true,ite_false]

end RawBindingReadout

namespace RawBindingScopeExit

/-- Keeping the whole frame makes an actual completed scope exit an
identity. Completeness and legitimate exposure order still matter. -/
theorem exit_retaining_all (frame : Frame) (visible : Visibility) (schedule : Schedule) (term : Value)
    (covers : ∀ name ∈ names frame, visible name = true) :
    exit frame visible schedule term = if complete frame visible schedule then some (term,frame) else none := by
  have neverDeparts (name : String) : departing frame visible name = false := by
    by_cases member : name ∈ names frame
    · simp [departing,covers name member]
    · simp [departing,member]
  have emptyRetirement : (names frame).filter (fun name => !(visible name)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro name present
    simp [covers name present]
  have noRefresh : refresh [] = id := by
    funext group
    cases group with
    | mk members root payload =>
      cases payload <;> simp [refresh,detachedGraph]
  unfold exit
  by_cases done : complete frame visible schedule
  · have lengths := done.1.length_eq
    rw [emptyRetirement,List.length_map,List.length_nil] at lengths
    have noEdits : schedule.removals = [] := List.length_eq_zero_iff.mp lengths
    simp only [ite_eq_left done,noEdits,retire,Bind.bind,Option.bind,Option.pure_def,expose,neverDeparts,
      Bool.false_eq_true,ite_false,Value.substitute_identity,noRefresh,List.map_id]
  · simp only [ite_eq_right done]

theorem exits_retaining_all_iff {frame : Frame} {visible : Visibility} {schedule : Schedule} {term projected : Value}
    {kept : Frame} (covers : ∀ name ∈ names frame, visible name = true) :
    Exits frame visible schedule term projected kept ↔
      complete frame visible schedule ∧ projected = term ∧ kept = frame := by
  rw [exit_exact,exit_retaining_all _ _ _ _ covers]
  by_cases done : complete frame visible schedule <;> simp [done,eq_comm]

#print axioms RawBindingReadout.walk_of_missing
#print axioms RawBindingReadout.materialize_empty
#print axioms exit_retaining_all
#print axioms exits_retaining_all_iff

end RawBindingScopeExit

end Mettapedia.Languages.MeTTa.HE
